import React, { useEffect, useMemo, useRef, useState } from 'react';
import { createRoot } from 'react-dom/client';
import * as THREE from 'three';
import { EffectComposer } from 'three/addons/postprocessing/EffectComposer.js';
import { RenderPass } from 'three/addons/postprocessing/RenderPass.js';
import { LuminosityHighPassShader } from 'three/addons/shaders/LuminosityHighPassShader.js';
import { ShaderPass } from 'three/addons/postprocessing/ShaderPass.js';
import { OutputPass } from 'three/addons/postprocessing/OutputPass.js';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { RectAreaLightUniformsLib } from 'three/addons/lights/RectAreaLightUniformsLib.js';

const h = React.createElement;
const TREE_VIEW = 4;
const CROWN_FLEX = 'smoothstep(.1,2.42,length(branch.xz))*.27';
const boot = JSON.parse(document.getElementById('winter-boot').textContent || '{}');
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const rand = (a, b) => a + Math.random() * (b - a);
const smoothstep = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
const routeBaseZ = 3.75;
const workerShovelScale = .795;
const bladeHalfWidth = .36;
const lipSamples = [-bladeHalfWidth, 0, bladeHalfWidth];
// One restrained night palette; all direct and particle lights share sources.
const WINTER_LIGHTING=Object.freeze({exposure:1.04,sky:0xb0c1d6,ground:0x293d52,skyIntensity:.82,moon:0xc8dcf4,moonIntensity:1.05,fill:0xffdfc2,fillIntensity:.52,rimIntensity:.24,environmentIntensity:.32,snow:0xe7edf0,snowR:.83,snowG:.865,snowB:.89,bloomStrength:.12,bloomRadius:.16,bloomThreshold:1.72,snowLightSlots:7});
const hash2 = (x, z) => { const n = Math.sin(x * 127.1 + z * 311.7) * 43758.5453; return n - Math.floor(n); };
function valueNoise(x, z) {
  const ix = Math.floor(x), iz = Math.floor(z), fx = x - ix, fz = z - iz;
  const sx = fx * fx * (3 - 2 * fx), sz = fz * fz * (3 - 2 * fz);
  const a = hash2(ix, iz), b = hash2(ix + 1, iz), c = hash2(ix, iz + 1), d = hash2(ix + 1, iz + 1);
  return (a + (b - a) * sx) * (1 - sz) + (c + (d - c) * sx) * sz;
}

// One clock drives travel, steps, the shovel and the snow removal front.
// Coordinates are relative to the shaft socket. Keep the lip at the same
// height as the contact solver and let the shoulders curl around the load.
function makeShovelBlade() {
  const vertices = [], indices = [], colors = [];
  const rows = 18, columns = 40, stride = columns + 1;
  const tint = new THREE.Color();
  for (let row = 0; row <= rows; row++) {
    const v = row / rows;
    const taper = 1 - smoothstep(.55, 1, v);
    const width = bladeHalfWidth + .009 * Math.sin(Math.PI * v) - .031 * (1 - smoothstep(0, .18, v));
    for (let col = 0; col <= columns; col++) {
      const u = col / columns * 2 - 1, edge = Math.abs(u);
      const rim = smoothstep(.78, 1, edge);
      const rib = Math.pow(Math.max(0, Math.cos(u * Math.PI * 6)), 6);
      const y = -.36 * v + (.048 - .042 * edge ** 4) * (1 - v) ** 5;
      const z = .063 * (1 - v) - .043 * Math.sin(Math.PI * v) + .083 * rim * taper
        + .011 * rib * Math.sin(Math.PI * v);
      vertices.push(u * width, y + .021 * edge ** 12 * v ** 8, z);
      tint.setHex(row === rows ? 0xb9cbd1 : row < 2 || col === 0 || col === columns ? 0xe5f4ff : 0x76afd4);
      tint.multiplyScalar(1 + .21 * rib - .20 * rim).toArray(colors, colors.length);
      if (row && col) {
        const i = row * stride + col;
        indices.push(i-stride-1, i-1, i, i-stride-1, i, i-stride);
      }
    }
  }
  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute('position', new THREE.Float32BufferAttribute(vertices, 3));
  geometry.setAttribute('color', new THREE.Float32BufferAttribute(colors, 3));
  geometry.setIndex(indices);
  geometry.computeVertexNormals();
  return geometry;
}


const strokeDuration=3.48, recoveryTime=3.8;
const throwStart=.665,throwEnd=.743;
const routeZ=x=>routeBaseZ+.13*Math.sin(x*.19);
const heading=(x,direction)=>Math.atan2(direction,direction*.13*.19*Math.cos(x*.19));
function sampleWorkerMotion(t,range,out={}) {
  const length=range*2,strokes=Math.ceil(length/.78),step=length/strokes,clearDuration=strokes*strokeDuration;
  const turnDuration=2.4,returnDuration=length/.76+.9,cycleDuration=clearDuration+turnDuration*2+returnDuration+recoveryTime;
  // The hare crosses between scoops. Only the worker's stride clock stops.
  const lap=Math.floor(t/cycleDuration),local=t-lap*cycleDuration;
  const hitStep=clamp(Math.round(strokes*.32),3,6),impact=hitStep*strokeDuration;
  const chase=local-impact,hold=clamp(chase,0,recoveryTime),phase=chase>=0&&chase<recoveryTime?impact:local-hold;
  const workStride=step*.5,returnStride=length/Math.round(length/.84);
  let turnProgress=0,x=-range,speed=0,lift=0,toss=0,direction=1,turn=0,stroke=0,stage='clear',distance=0;
  let yaw=heading(x,1),windup=0,drive=0,cut=0,unload=0,reach=0,index=0;
  const clearing=phase<clearDuration;
  if(clearing){
    index=Math.floor(phase/strokeDuration);
    stroke=phase/strokeDuration-index;
    // Ease into a nearly uniform push. The last step finishes before lifting.
    const u=clamp((stroke-.082)/.416,0,1),ramp=.195;
    const integral=u<ramp?u*u/(2*ramp):u>1-ramp?1-ramp-(1-u)**2/(2*ramp):u-ramp/2;
    const move=integral/(1-ramp);
    distance=(index+move)*step;
    x=distance-range;
    speed=step*Math.min(1,u/ramp,(1-u)/ramp)/(.416*strokeDuration*(1-ramp));
    yaw=heading(x,1);
    // Set the edge, finish the push, then rock the handle back under the load.
    cut=smoothstep(0,.081,stroke)*(1-smoothstep(.525,.608,stroke));
    drive=smoothstep(.006,.142,stroke)*(1-smoothstep(.509,.659,stroke));
    reach=smoothstep(.115,.504,stroke)*(1-smoothstep(.52,.63,stroke));
    windup=smoothstep(.365,.516,stroke)*(1-smoothstep(.54,.668,stroke));
    lift=smoothstep(.518,.72,stroke)*(1-smoothstep(.782,.994,stroke));
    toss=smoothstep(.598,.766,stroke)*(1-smoothstep(.794,.958,stroke));
    unload=clamp((stroke-throwStart)/(throwEnd-throwStart),0,1);
  }else if(phase>=clearDuration+turnDuration&&phase<clearDuration+turnDuration+returnDuration){
    stage='return';direction=-1;lift=.8;
    const u=(phase-clearDuration-turnDuration)/returnDuration,ramp=.9/returnDuration;
    const integral=u<ramp?u*u/(2*ramp):u>1-ramp?1-ramp-(1-u)**2/(2*ramp):u-ramp/2;
    // Vary the pace without shifting the turnaround or the planted feet.
    const progress=integral/(1-ramp),a=2*Math.PI*progress;
    distance=length*(progress+.006*Math.sin(2*a)-.002*Math.sin(3*a));
    x=range-distance;
    const tempo=1+2*Math.PI*(.012*Math.cos(2*a)-.006*Math.cos(3*a));
    speed=tempo*length/(returnDuration*(1-ramp))*Math.min(1,u/ramp,(1-u)/ramp);
    yaw=heading(x,-1);
  }else{
    const right=phase<clearDuration+turnDuration;
    stage=right?'turn-right':'turn-left';
    direction=right?1:-1;x=range*direction;
    const seconds=phase-(right?clearDuration:clearDuration+turnDuration+returnDuration);
    turnProgress=smoothstep(.06,turnDuration-.06,seconds);
    turn=Math.sin(turnProgress*Math.PI);
    lift=.8*(right?smoothstep(0,.64,seconds):1-smoothstep(turnDuration-.64,turnDuration,seconds));
    yaw=heading(x,direction)-direction*Math.PI*turnProgress;
  }
  const stride=clearing?workStride:returnStride,gait=distance/stride;
  const cadence=smoothstep(.018,.36,speed),load=clearing?1-unload:0;
  // Run the same hand-off backwards at the other end of the lane.
  const pivot=clearing?0:stage==='return'?1:direction>0?turnProgress:1-turnProgress;
  const release=smoothstep(.008,.165,pivot),drag=smoothstep(.09,.82,pivot);
  const sweep=2.99*smoothstep(.15,.96,pivot);
  const swing=stage==='return'?cadence*Math.cos(gait*2*Math.PI-.24):0;
  Object.assign(out,{step,turnProgress,release,drag,sweep,swing,x,z:routeZ(x),yaw,speed,lift,toss,stroke,turn,stage,direction,clearing,
    chase,impact,hold,hitX:hitStep*step-range,passIndex:lap,passStart:lap*cycleDuration,clearDuration,cycleDuration,workStride,returnStride,stride,gait,cadence,
    drive,cut,windup,reach,load,unload,index});
  return out;
}


function makeTreeGlyphAtlas(characters) {
  const tile = 64;
  const canvas = document.createElement('canvas');
  canvas.width = 4 * tile;
  canvas.height = 2 * tile;
  const ctx = canvas.getContext('2d');
  ctx.fillStyle = '#b7ffd2';
  ctx.font = 'bold 47px monospace';
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  for (const [index, char] of characters.entries()) {
    const x = ((index % 4) + .5) * tile;
    const y = (Math.floor(index / 4) + .5) * tile;
    ctx.fillText(char, x, y + 2);
  }
  const atlas = new THREE.CanvasTexture(canvas);
  atlas.colorSpace = THREE.SRGBColorSpace;
  atlas.anisotropy = 4;
  return atlas;
}

// The finale overlaps at most five shells. Centres are world positions, w is the burning radius.
const BURST_SLOTS = 5;
const BURST_LIGHTS = `
  uniform int burstCount;
  uniform vec4 burstCenter[${BURST_SLOTS}];
  uniform vec3 burstEnergy[${BURST_SLOTS}];
`;

// Interpolate broad reflected light across the terrain and timber, keeping pixel work local to glossy surfaces.
function lightWinterSurface(shader,lights,ground){
  Object.assign(shader.uniforms,lights);
  const varyings='varying vec3 vBurstWash;\n'+(ground?'varying vec3 vBurstGloss;\n':'');
  shader.vertexShader=BURST_LIGHTS+varyings+shader.vertexShader.replace(
    '#include <project_vertex>',`#include <project_vertex>
    vBurstWash=vec3(0.);
    ${ground?'vBurstGloss=vec3(0.);':''}
    if(burstCount>0){
      vec3 n=normalize(transformedNormal);
      for(int i=0;i<burstCount;i++){
        vec4 shell=burstCenter[i];
        vec3 delta=(viewMatrix*vec4(shell.xyz,1.)).xyz-mvPosition.xyz;
        float d2=max(dot(delta,delta),1.);
        vec3 L=delta*inversesqrt(d2);
        float incidence=dot(n,L);
        vec3 energy=burstEnergy[i]*(215./(112.+d2));
        ${ground?`
          // A widening penumbra behind the fir as the firework opens.
          vec2 offset=shell.xz-vWinterGroundXZ;
          float u=clamp(-dot(vWinterGroundXZ,offset)/max(dot(offset,offset),.01),0.,1.);
          float height=mix(transformed.y,shell.y,u);
          float extent=max(0.,2.52-.36*height);
          float blur=.42+u*shell.w;
          float shade=1.-smoothstep(extent-blur,extent+blur,length(vWinterGroundXZ+offset*u));
          energy*=1.-.72*shade*(1.-smoothstep(5.,7.,height));
          vec3 H=normalize(L-normalize(mvPosition.xyz));
          float gloss=max(dot(n,H),0.);
          vBurstGloss+=energy*(pow(gloss,38.)+.35*pow(gloss,11.));
          vBurstWash+=energy*(.12+.78*max(incidence,0.));
        `:`
          // Snow bounces a little light back onto the shaded side of the logs.
          float wrap=max(0.,(incidence+.36)/1.36);
          vBurstWash+=energy*(.13+.55*wrap);
        `}
      }
    }`);
  shader.fragmentShader=varyings+shader.fragmentShader.replace('#include <emissivemap_fragment>',
    `#include <emissivemap_fragment>
    ${ground?`
      if(burstCount>0){
        float crystal=texture2D(bumpMap,vBumpMapUv).r;
        float ice=.18+1.5*smoothstep(.525,.608,crystal);
        float sheen=mix(ice,.35+1.6*roadGrain.g,winterRoadClear);
        totalEmissiveRadiance+=diffuseColor.rgb*vBurstWash+vBurstGloss*sheen;
      }
    `:`
      totalEmissiveRadiance+=diffuseColor.rgb*vBurstWash;
    `}`);
  if(ground)shader.fragmentShader='uniform int burstCount;\n'+shader.fragmentShader;
}

function decorateBaubleMaterial(material,lights) {
  material.onBeforeCompile=shader=>{
    Object.assign(shader.uniforms,lights);
    const varyings=`
      varying vec3 vGlobe;
      varying vec2 vStyle;
      varying vec3 vFirSurface;
      flat varying vec4 vGlassLamps;
    `;
    shader.vertexShader=FIR_LIGHT_COORDS+varyings+`
      attribute vec2 ornamentStyle;
      attribute vec4 glassLamps;
    `+shader.vertexShader
      .replace('#include <begin_vertex>', `#include <begin_vertex>
        vGlobe=position;
        vStyle=ornamentStyle;
        vGlassLamps=glassLamps;`)
      .replace('#include <project_vertex>', `#include <project_vertex>
        vFirSurface=firPoint(mvPosition.xyz);`);
    shader.fragmentShader=BURST_LIGHTS+varyings+`
      uniform mat4 firWorld;
      uniform sampler2D firLamps;
      // Reflected area of a nearby bulb, softened by the glass finish.
      // Widen subpixel highlights while conserving their energy at distance.
      vec3 glassLight(int i,vec3 reflected,vec3 N,float footprint){
        vec4 bulb=texelFetch(firLamps,ivec2(i,0),0);
        vec3 delta=bulb.xyz-vFirSurface;
        float d2=max(dot(delta,delta),.0025);
        vec3 L=delta*inversesqrt(d2);
        float nDotL=dot(N,L);
        float angle=max(0.,1.-dot(reflected,L));
        float area=bulb.w*bulb.w/d2;
        float spread=.0033+area*.40;
        float width=spread+footprint;
        float core=exp2(-angle/width)*spread/width;
        float penumbra=exp2(-angle/(.046+width));
        vec3 energy=texelFetch(firLamps,ivec2(i,1),0).rgb;
        float attenuation=1./(1.+d2*4.6);
        float grazing=smoothstep(-.05,.17,nDotL);
        return (energy*(.076*max(nDotL,0.)+.27*penumbra*grazing)
               +(energy+vec3(dot(energy,vec3(.074))))*(4.05*core*grazing))*attenuation;
      }
    `+shader.fragmentShader
      .replace('#include <color_fragment>',`#include <color_fragment>
        vec3 globe=normalize(vGlobe);
        float lat=globe.y;
        float angle=atan(globe.z,globe.x)+vStyle.y;
        float weave=abs(fract(angle*.95493+.5)-.5)*2.;
        float diamond=abs(abs(lat)+.29*weave-.29);
        float stripe=abs(abs(lat)-.37);
        float scroll=abs(lat-.115*sin(angle*5.));
        float w=clamp(fwidth(lat),.006,.28);
        float d=vStyle.x<.5?min(stripe,diamond):vStyle.x<1.5?min(scroll,stripe):abs(abs(lat)-.62);
        float gold=(1.-smoothstep(.012,.036+w*.70,d))*min(1.,.096/w);
        vec3 enamel=diffuseColor.rgb;
        diffuseColor.rgb=mix(enamel,vec3(1.,.63,.19),gold);
      `)
      .replace('#include <roughnessmap_fragment>',`#include <roughnessmap_fragment>
        roughnessFactor=mix(roughnessFactor,.29,gold);`)
      .replace('#include <emissivemap_fragment>',`#include <emissivemap_fragment>
        vec3 eye=normalize(vViewPosition);
        vec3 ray=inverseTransformDirection(reflect(-eye,normal),viewMatrix);
        vec3 reflected=normalize(ray*mat3(firWorld));
        vec3 N=normalize(inverseTransformDirection(normal,viewMatrix)*mat3(firWorld));
        vec3 pixel=fwidth(reflected);
        float footprint=clamp(.047*dot(pixel,pixel),.0005,.072);
        vec3 lamps=glassLight(int(vGlassLamps.x),reflected,N,footprint)
                  +glassLight(int(vGlassLamps.y),reflected,N,footprint)
                  +glassLight(int(vGlassLamps.z),reflected,N,footprint)
                  +glassLight(int(vGlassLamps.w),reflected,N,footprint);
        float rim=pow(1.-clamp(dot(eye,normal),0.,1.),3.);
        float snow=smoothstep(.22,.37,-ray.y)*(1.-.62*smoothstep(.42,.93,-ray.y));
        float north=pow(max(0.,dot(ray,normalize(vec3(-.72,.8,.42)))),35.);
        totalEmissiveRadiance+=lamps*(1.-.22*gold)
          +enamel*(.135+.21*rim)+vec3(.33,.145,.024)*gold
          +vec3(.17,.254,.38)*(rim*.68+snow*.19)
          +vec3(.59,.65,.71)*north*.30;
        vec3 reflection=reflect(-eye,normal);
        // Project the expanding shell into the polished glass using its reflected view ray.
        for(int i=0;i<burstCount;i++){
          vec4 shell=burstCenter[i];
          vec3 delta=(viewMatrix*vec4(shell.xyz,1.)).xyz+vViewPosition;
          float invDistance=inversesqrt(max(1.,dot(delta,delta)));
          vec3 L=delta*invDistance;
          float angularRadius=shell.w*invDistance;
          float separation=length(reflection-L);
          float spread=.0038+footprint+gold*.006;
          float edge=separation-angularRadius;
          float arc=exp2(-edge*edge/spread);
          float pool=exp2(-separation*separation/(.105+angularRadius*angularRadius));
          float grazing=smoothstep(-.05,.32,dot(normal,L));
          float sparkle=arc*(.024/(.009+spread))/(1.+angularRadius*4.);
          vec3 light=burstEnergy[i];
          // Coloured snow is reflected below the horizon on the side of the burst.
          float bounce=snow*max(0.,dot(ray.xz,shell.xyz.xz)*invDistance+.3);
          totalEmissiveRadiance+=light*bounce*(.29+rim*.27);
          totalEmissiveRadiance+=light*(enamel*.23*max(0.,dot(normal,L))
            +grazing*(pool*(.65+.98*rim)+sparkle*(3.25-1.23*gold)));
        }
      `);
  };
  material.customProgramCacheKey=()=> 'nytree-etched-glass-local-lights-v3';
}

function makeSnowTexture() {
  const c=document.createElement('canvas');c.width=c.height=32;const x=c.getContext('2d'),g=x.createRadialGradient(16,16,1,16,16,15);g.addColorStop(0,'rgba(255,255,255,1)');g.addColorStop(.4,'rgba(238,251,255,.92)');g.addColorStop(1,'rgba(205,238,250,0)');x.fillStyle=g;x.fillRect(0,0,32,32);const t=new THREE.CanvasTexture(c);t.colorSpace=THREE.SRGBColorSpace;return t;
}
// One repeatable, tileable noise field for the polar sky, sampled at different
// scales. The lunar surface stays fixed while the high haze passes over it.
function makeSkyNoise() {
  const size=256, pixels=new Uint8Array(size*size);
  let seed=81819;
  for(let i=0;i<pixels.length;i++){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    pixels[i]=seed>>>24;
  }
  const map=new THREE.DataTexture(pixels,size,size,THREE.RedFormat);
  map.wrapS=map.wrapT=THREE.RepeatWrapping;
  map.minFilter=map.magFilter=THREE.LinearFilter;
  map.needsUpdate=true;
  return map;
}
function makeNaturalSnowTexture(crystal=false) {
  const canvas=document.createElement('canvas');canvas.width=canvas.height=64;const ctx=canvas.getContext('2d');
  if(crystal){ctx.translate(32,32);ctx.strokeStyle='rgba(235,247,255,.9)';ctx.lineWidth=2.4;ctx.lineCap='round';for(let arm=0;arm<6;arm++){ctx.save();ctx.rotate(arm*Math.PI/3);ctx.beginPath();ctx.moveTo(0,0);ctx.lineTo(0,-22);for(const y of [-10,-16]){ctx.moveTo(0,y);ctx.lineTo(-5,y-5);ctx.moveTo(0,y);ctx.lineTo(5,y-5);}ctx.stroke();ctx.restore();}}
  else{const g=ctx.createRadialGradient(32,32,1,32,32,25);g.addColorStop(0,'rgba(245,251,255,.95)');g.addColorStop(.45,'rgba(235,246,253,.72)');g.addColorStop(.8,'rgba(226,240,251,.18)');g.addColorStop(1,'rgba(226,240,251,0)');ctx.fillStyle=g;ctx.fillRect(0,0,64,64);}
  const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;return texture;
}
function makeSnowSurfaceTexture() {
  const size=512,canvas=document.createElement('canvas');canvas.width=canvas.height=size;
  const ctx=canvas.getContext('2d');ctx.fillStyle='#ffffff';ctx.fillRect(0,0,size,size);
  let state=0x4e595452;const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  for(let i=0;i<150;i++){
    const y=random()*size,start=-80+random()*size,span=110+random()*250,drift=-32+random()*64;
    ctx.beginPath();ctx.moveTo(start,y);ctx.bezierCurveTo(start+span*.3,y+drift*.25,start+span*.68,y-drift*.4,start+span,y+drift);
    ctx.strokeStyle=random()<.65?'rgba(157,197,215,.075)':'rgba(255,255,255,.24)';ctx.lineWidth=.35+random()*1.1;ctx.stroke();
  }
  for(let i=0;i<12000;i++){
    const x=random()*size,y=random()*size,r=.2+random()*1.15;
    ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);
    ctx.fillStyle=random()<.7?'rgba(255,255,255,.42)':`rgba(117,164,188,${.035+random()*.09})`;ctx.fill();
  }
  const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;texture.wrapS=texture.wrapT=THREE.RepeatWrapping;texture.repeat.set(12,14);texture.anisotropy=8;return texture;
}

function makeFootprintTexture() {
  const canvas=document.createElement('canvas');canvas.width=128;canvas.height=256;const ctx=canvas.getContext('2d');
  ctx.translate(64,128);
  ctx.beginPath();ctx.moveTo(-31,-96);ctx.quadraticCurveTo(-45,-77,-42,-20);ctx.bezierCurveTo(-45,39,-42,100,-23,111);ctx.quadraticCurveTo(0,125,23,111);ctx.bezierCurveTo(42,100,45,39,42,-20);ctx.quadraticCurveTo(45,-77,31,-96);ctx.quadraticCurveTo(0,-107,-31,-96);ctx.closePath();
  const shade=ctx.createLinearGradient(-42,0,42,0);shade.addColorStop(0,'rgba(160,184,194,.1)');shade.addColorStop(.13,'rgba(139,163,177,.72)');shade.addColorStop(.5,'rgba(113,144,162,.8)');shade.addColorStop(.87,'rgba(139,163,177,.72)');shade.addColorStop(1,'rgba(160,184,194,.1)');ctx.fillStyle=shade;ctx.fill();ctx.clip();
  ctx.lineCap='round';ctx.lineJoin='round';ctx.strokeStyle='rgba(210,226,231,.72)';ctx.lineWidth=7;
  for(let row=0;row<8;row++){const y=-77+row*23;ctx.beginPath();ctx.moveTo(-31,y+7);ctx.lineTo(-9,y-3);ctx.lineTo(0,y+4);ctx.lineTo(9,y-3);ctx.lineTo(31,y+7);ctx.stroke();}
  ctx.strokeStyle='rgba(95,128,149,.68)';ctx.lineWidth=9;ctx.beginPath();ctx.moveTo(-34,-38);ctx.quadraticCurveTo(0,-46,34,-38);ctx.stroke();
  const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;texture.anisotropy=4;return texture;
}

function makeNeedleSurfaceTexture() {
  const canvas=document.createElement('canvas');canvas.width=canvas.height=512;const ctx=canvas.getContext('2d');ctx.fillStyle='#808080';ctx.fillRect(0,0,512,512);
  let seed=0x464952;const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
  for(let i=0;i<5200;i++){
    const x=random()*512,y=random()*512,length=4+random()*15,angle=-.8+random()*1.6,gray=Math.round(78+random()*98);ctx.strokeStyle=`rgb(${gray},${gray},${gray})`;ctx.lineWidth=.5+random()*.7;
    for(const wrapX of [-512,0,512])for(const wrapY of [-512,0,512]){ctx.beginPath();ctx.moveTo(x+wrapX,y+wrapY);ctx.lineTo(x+wrapX+Math.sin(angle)*length,y+wrapY+Math.cos(angle)*length);ctx.stroke();}
  }
  const texture=new THREE.CanvasTexture(canvas);texture.wrapS=texture.wrapT=THREE.RepeatWrapping;texture.repeat.set(5,2.5);return texture;
}

function makeGiftTexture(seed) {
  const c = document.createElement('canvas'); c.width = 256; c.height = 256;
  const x = c.getContext('2d');
  const g = x.createLinearGradient(0, 0, 256, 256);
  g.addColorStop(0, seed % 2 ? '#edd08a' : '#f1d89b'); g.addColorStop(.48, '#dfb966'); g.addColorStop(1, '#c99a49');
  x.fillStyle = g; x.fillRect(0, 0, 256, 256);
  x.globalAlpha = .59; x.fillStyle = '#fff3cf'; x.font = 'bold 17px monospace';
  for (let row = 0; row < 16; row++) for (let col = 0; col < 16; col++) x.fillText(['+','*','.','x'][((row * 7 + col * 13 + seed) % 4)], col * 16 + 2, row * 16 + 15);
  x.globalAlpha = 1; const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; t.wrapS = t.wrapT = THREE.RepeatWrapping; return t;
}

// A closed ribbon strip has a real cross-section, twists, and casts shadows.
function makeRibbonGeometry(points,width,segments=40) {
  const curve=new THREE.CatmullRomCurve3(points),positions=[],uvs=[],indices=[];
  const tangent=new THREE.Vector3(),across=new THREE.Vector3(),normal=new THREE.Vector3(),rotation=new THREE.Quaternion();
  for(let i=0;i<=segments;i++){
    const t=i/segments,p=curve.getPoint(t);curve.getTangent(t,tangent).normalize();
    across.crossVectors(tangent,new THREE.Vector3(0,0,1));if(across.lengthSq()<.001)across.set(1,0,0);across.normalize();
    rotation.setFromAxisAngle(tangent,.32*Math.sin(t*Math.PI*2));across.applyQuaternion(rotation);normal.crossVectors(across,tangent).normalize();
    const half=width*(.45+.05*Math.sin(t*Math.PI));
    for(const [side,face] of [[-1,1],[1,1],[1,-1],[-1,-1]]){positions.push(p.x+across.x*half*side+normal.x*.004*face,p.y+across.y*half*side+normal.y*.004*face,p.z+across.z*half*side+normal.z*.004*face);uvs.push((side+1)*.5,t);}
    if(i<segments)for(let edge=0;edge<4;edge++){const a=i*4+edge,b=i*4+(edge+1)%4,c=a+4,d=b+4;indices.push(a,b,c,b,d,c);}
  }
  indices.push(0,2,1,0,3,2);const end=segments*4;indices.push(end,end+1,end+2,end,end+2,end+3);
  const geometry=new THREE.BufferGeometry();geometry.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));geometry.setAttribute('uv',new THREE.Float32BufferAttribute(uvs,2));geometry.setIndex(indices);geometry.computeVertexNormals();return geometry;
}
function makeGiftBoxGeometry(w,h,d,bevelSegments=2) {
  const bevel=.014,shape=new THREE.Shape();shape.moveTo(-w/2+bevel,-h/2+bevel);shape.lineTo(w/2-bevel,-h/2+bevel);shape.lineTo(w/2-bevel,h/2-bevel);shape.lineTo(-w/2+bevel,h/2-bevel);shape.closePath();
  const geometry=new THREE.ExtrudeGeometry(shape,{depth:d-2*bevel,steps:1,bevelEnabled:true,bevelSize:bevel,bevelThickness:bevel,bevelSegments});geometry.translate(0,0,-d/2+bevel);
  const p=geometry.attributes.position,n=geometry.attributes.normal,uv=geometry.attributes.uv;
  for(let i=0;i<p.count;i++){const x=Math.abs(n.getX(i)),y=Math.abs(n.getY(i)),z=Math.abs(n.getZ(i));if(z>=x&&z>=y)uv.setXY(i,p.getX(i)/w+.5,p.getY(i)/h+.5);else if(x>=y)uv.setXY(i,p.getZ(i)/d+.5,p.getY(i)/h+.5);else uv.setXY(i,p.getX(i)/w+.5,p.getZ(i)/d+.5);}
  return geometry;
}

function mapSurfaceUV(geometry,tile=1.6,repeatX=1,repeatY=1) {
  const p=geometry.attributes.position,n=geometry.attributes.normal,uv=geometry.attributes.uv;if(!uv)return geometry;
  for(let i=0;i<p.count;i++){
    const x=Math.abs(n.getX(i)),y=Math.abs(n.getY(i)),z=Math.abs(n.getZ(i));
    const u=y>=x&&y>=z?p.getX(i):x>=z?p.getZ(i):p.getX(i),v=y>=x&&y>=z?p.getZ(i):p.getY(i);uv.setXY(i,u/(tile*repeatX),v/(tile*repeatY));
  }
  return geometry;
}

// Closed, tapered leaflets give each spray a real thickness and a dark underside.
// A bough has a curved central stem and ten independently banked lateral
// shoots. The fold down each shoot remains visible in a grazing view.
function makeCrownShoot() {
  const pos=[],uv=[],tints=[],index=[];
  function vertex(x,y,z,u,v,shade){
    pos.push(x,y,z);
    uv.push(u,v);
    tints.push(shade*.94,shade,shade*(.92+v*.11));
  }
  const arc=z=>.22*z*z+.052*z;
  const stem=(u,v)=>{
    const z=-.34+v*.66;
    vertex(u*.076,arc(z)-.021*Math.abs(u),z,.5+.49*u,v,.62+.55*v);
  };
  for(let i=0;i<=4;i++){
    stem(-1,i/4);stem(0,i/4);stem(1,i/4);
    if(i>0)for(let j=0;j<2;j++){
      const n=i*3+j;
      index.push(n-3,n,n-2,n-2,n,n+1);
    }
  }
  for(const side of [-1,1])for(let i=0;i<5;i++){
    const t=i/4,z=-.306+.098*i+.022*hash2(i,side);
    const dx=side*(.205-.104*t)*(.92+.18*hash2(side,i+3)),dz=.178+.036*hash2(i,side+3);
    const width=.077-.017*t,twist=.058*hash2(i,side+10)-.027;
    const lift=.085*hash2(i+5,side)-.045+.015*t;
    const n=pos.length/3,inv=width/Math.hypot(dx,dz);
    function leaflet(u,v){
      const offset=u*inv*(1.05-.23*v),edge=Math.abs(u);
      const y=arc(z+dz*v)+lift*v+twist*u+.021*(1-edge)-.019*edge;
      vertex(v*dx+dz*offset,y,z+v*dz-dx*offset,.5+.495*u,v,
        .66+.49*v+.14*(1-edge)+.055*t);
    }
    leaflet(-1,0);leaflet(-1,1);leaflet(1,1);leaflet(1,0);leaflet(0,.52);
    for(let k=0;k<4;k++)index.push(n+k,n+(k+1)%4,n+4);
  }
  const geo=new THREE.BufferGeometry();
  geo.setIndex(index);
  geo.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));
  geo.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));
  geo.setAttribute('color',new THREE.Float32BufferAttribute(tints,3));
  geo.computeVertexNormals();
  return geo;
}

// Four hand-shaped needle patterns share a mipmapped atlas. Draw individual
// tapered needles only once at startup, including the silvery underside.
function makeFirAtlas(){
  const canvas=document.createElement('canvas'),w=256,h=384;
  canvas.width=w*2;canvas.height=h*2;
  const ctx=canvas.getContext('2d');
  let seed=81271;
  const random=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296);
  const blade=(x,y,bx,by,width,curve,ink)=>{
    ctx.fillStyle=ink;
    ctx.beginPath();
    ctx.moveTo(x,y+width);
    ctx.quadraticCurveTo((bx+x)*.5,(by+y)*.5+curve+width,bx,by);
    ctx.quadraticCurveTo((bx+x)*.5,(by+y)*.5+curve-width*.58,x,y-width);
    ctx.fill();
  };
  for(let slot=0;slot<4;slot++){
    ctx.save();
    ctx.translate((slot%2)*w,slot<2?h:0);
    ctx.beginPath();ctx.rect(5,5,w-10,h-10);ctx.clip();
    const phase=slot*2.35;
    const spine=t=>w*.5+Math.sin(phase+t*4.6)*11*(1-t);
    ctx.beginPath();
    for(let i=0;i<=32;i++)ctx.lineTo(spine(i/32),h-9-i*9.85);
    ctx.lineWidth=9;
    ctx.strokeStyle='#694735';ctx.stroke();
    ctx.lineWidth=3;ctx.strokeStyle='#b2834b';ctx.stroke();
    for(let layer=0;layer<3;layer++){
      const count=[53,36,23][layer];
      for(let i=0;i<count;i++)for(const side of [-1,1]){
        const v=(i+random())/count,x=spine(v)+side*random()*5,y=h-10-v*310;
        const length=(67+random()*41)*(1-.32*v);
        const angle=(.58+.87*random())*(1-.64*v*v)*(1-.19*layer);
        const bx=x+side*Math.sin(angle)*length,by=y-Math.cos(angle)*length;
        const bend=4+random()*14,width=3.1+random()*3.8-layer*.49;
        const l=14+layer*7+random()*12+v*9;
        const hue=141+random()*18+layer*2;
        blade(x,y,bx,by,width,bend,'hsl('+hue+',44%,'+l+'%)');
        if(layer>0)blade(x,y-1,bx,by,.97,bend,'hsl('+(hue+4)+',37%,'+(l+19)+'%)');
      }
    }
    if(slot>=2){
      // Snow settles in pockets on the top of a shoot, leaving its
      // silhouette and youngest needles free.
      for(let patch=0;patch<(slot===3?4:2);patch++){
        const t=.1+.73*random(),x=spine(t)+random()*52-26,y=h-t*310-44;
        const r=(slot===3?21:15)+random()*12;
        for(let j=0;j<12;j++){
          const a=x+(random()-.5)*r*2.3,b=y+(random()-.5)*r*1.6,s=r*(.26+.54*random());
          const ice=ctx.createLinearGradient(a,b-s,a,b+s);
          ice.addColorStop(0,'#f5fcff');ice.addColorStop(.58,'#c7dee7');ice.addColorStop(1,'#789cba');
          ctx.fillStyle=ice;ctx.beginPath();ctx.ellipse(a,b,s,s*.8,0,0,Math.PI*2);ctx.fill();
        }
      }
      for(let j=0;j<112;j++){
        const t=random(),x=spine(t)+(random()-.5)*(182-t*103),y=h-47-310*t;
        ctx.fillStyle='#ceeaff';ctx.beginPath();ctx.arc(x,y,random()*2.7+.75,0,Math.PI*2);ctx.fill();
      }
    }
    ctx.restore();
  }
  const map=new THREE.CanvasTexture(canvas);
  map.colorSpace=THREE.SRGBColorSpace;
  map.anisotropy=2;
  return map;
}

function makeFirInterior(atlas){
  const canvas=document.createElement('canvas');
  canvas.width=canvas.height=768;
  const ctx=canvas.getContext('2d');
  ctx.fillStyle='#0c332c';ctx.fillRect(0,0,768,768);
  for(let i=0;i<240;i++){
    const x=hash2(i,1)*768,y=hash2(i,2)*768,angle=Math.PI+hash2(i,7)*1.46-.73;
    const length=82+hash2(i,6)*126;
    for(const offsetX of [0,x<384?768:-768])for(const offsetY of [0,y<384?768:-768]){
      ctx.save();ctx.translate(x+offsetX,y+offsetY);ctx.rotate(angle);
      ctx.drawImage(atlas.image,(i%2)*256,384,256,384,-.36*length,-.5*length,.72*length,length);
      ctx.restore();
    }
  }
  const map=new THREE.CanvasTexture(canvas);
  map.wrapS=map.wrapT=THREE.RepeatWrapping;
  map.repeat.set(4,1.3);
  map.colorSpace=THREE.SRGBColorSpace;
  return new THREE.MeshLambertMaterial({map,vertexColors:true,emissive:0x061d19,emissiveIntensity:.3});
}

function makeFairyLampMaterial(){
  const m=new THREE.MeshBasicMaterial({toneMapped:false});
  m.onBeforeCompile=shader=>{
    shader.vertexShader='varying vec3 vLampNormal; varying vec3 vLampEye;\n'+shader.vertexShader
      .replace('#include <project_vertex>',`#include <project_vertex>
        vLampNormal=mat3(modelViewMatrix)*mat3(instanceMatrix)*normal;
        vLampEye=-mvPosition.xyz;`);
    shader.fragmentShader='varying vec3 vLampNormal; varying vec3 vLampEye;\n'+shader.fragmentShader
      .replace('#include <color_fragment>',`#include <color_fragment>
        vec3 N=normalize(vLampNormal);
        float face=max(0.,dot(N,normalize(vLampEye)));
        float strength=max(diffuseColor.r,max(diffuseColor.g,diffuseColor.b));
        float hot=face*face*face;
        float bead=pow(max(0.,dot(N,vec3(-.413,.591,.693))),24.);
        diffuseColor.rgb=diffuseColor.rgb*(.34+hot*1.95)+vec3(1.,.89,.72)*strength*hot*hot*.57
                       +vec3(.48,.62,.75)*bead*(.06+strength*.38);
      `);
  };
  m.customProgramCacheKey=()=> 'nytree-frosted-bulb-v1';
  return m;
}

// Only the colour row changes as the lights chase around the tree.
// Indexed lookups replace a scene-wide point light per miniature bulb.
function makeGarlandTable(bulbs){
  const n=bulbs.length,data=new Float32Array(8*n);
  for(let i=0;i<n;i++){
    const b=bulbs[i];
    data[i*4]=b.x;
    data[i*4+1]=b.y;
    data[i*4+2]=b.z;
    data[i*4+3]=b.size;
  }
  const map=new THREE.DataTexture(data,n,2,THREE.RGBAFormat,THREE.FloatType);
  map.needsUpdate=true;
  return map;
}

// One search on construction. The wire and every attachment rotate together.
function nearestTreeLamps(bulbs,x,y,z,out,offset,count){
  const best=[Infinity,Infinity,Infinity,Infinity];
  for(let i=0;i<bulbs.length;i++){
    const lamp=bulbs[i],dy=lamp.y-y;
    if(dy*dy>=best[count-1])continue;
    const dx=lamp.x-x,dz=lamp.z-z,d=dx*dx+dy*dy+dz*dz;
    if(d>=best[count-1])continue;
    let j=count-1;
    while(j>0&&d<best[j-1]){
      out[offset+j]=out[offset+j-1];
      best[j]=best[j-1];
      j--;
    }
    out[offset+j]=i;
    best[j]=d;
  }
}

const FIR_LIGHT_COORDS=`
  uniform mat4 firWorld;
  // Convert the final wind-displaced vertex to the unscaled tree space.
  vec3 firPoint(vec3 viewPoint){
    mat4 firView=viewMatrix*firWorld;
    return ((viewPoint-firView[3].xyz)*mat3(firView))/dot(firView[0].xyz,firView[0].xyz);
  }
`;

function makeShootMaterial(map,lights,sky){
  const material=new THREE.MeshBasicMaterial({
    map,vertexColors:true,side:THREE.DoubleSide,alphaTest:.285
  });
  material.name='fir-needle-sprigs';
  material.onBeforeCompile=shader=>{
    Object.assign(shader.uniforms,lights,{
      moonBearing:sky.moonDirection,skyFlash:sky.shellFlash,skyLight:sky.shellColor
    });
    shader.vertexShader=FIR_LIGHT_COORDS+`
      attribute vec4 shootLights;
      uniform sampler2D firLamps;
      uniform vec3 moonBearing,skyLight;
      uniform float skyFlash;
      varying vec3 vNeedleLight;
      varying vec3 vWinterFill;
      vec3 spill(vec3 p,int i){
        vec3 delta=texelFetch(firLamps,ivec2(i,0),0).xyz-p;
        float falloff=max(0.,1.-1.85*dot(delta,delta));
        float weight=falloff*falloff/(1.+83.*dot(delta,delta));
        return texelFetch(firLamps,ivec2(i,1),0).rgb*weight;
      }
    `+shader.vertexShader
      .replace('#include <uv_vertex>',`#include <uv_vertex>
        vMapUv=(vMapUv+vec2(mod(shootLights.w,2.),floor(shootLights.w*.5)))*.5;
      `)
      .replace('#include <project_vertex>',`#include <project_vertex>
        vec3 pFir=firPoint(mvPosition.xyz);
        // Two-sided needles use a wrapped sky term and a cold rim.
        // The falloff is interpolated across each small folded leaflet.
        vec3 n=normalize(mat3(modelMatrix)*mat3(instanceMatrix)*normal);
        float sky=.19+.26*abs(n.y);
        float grazing=abs(dot(n,moonBearing));
        float radial=length(pFir.xz)+.42*pFir.y;
        float outer=smoothstep(1.95,2.77,radial);
        float ao=.53+.47*outer;
        vWinterFill=(vec3(.64,.74,.96)*sky+vec3(.15,.17,.23)*grazing)*ao
          +vec3(.074,.073,.055)+skyLight*(.17*skyFlash);
        vNeedleLight=spill(pFir,int(shootLights.x))+spill(pFir,int(shootLights.y))+spill(pFir,int(shootLights.z));
      `);
    shader.fragmentShader='varying vec3 vWinterFill; varying vec3 vNeedleLight;\n'+shader.fragmentShader
      .replace('#include <color_fragment>',`#include <color_fragment>
        // Needle wax scatters some lamp light even on a dark green surface.
        diffuseColor.rgb=diffuseColor.rgb*vWinterFill+vec3(.002,.006,.005)
                       +vNeedleLight*(.085+diffuseColor.rgb*.64);
      `);
  };
  material.customProgramCacheKey=()=> 'nytree-needle-spill-v1';
  return material;
}

function makeFirSprayGeometry(snow=false,pairs=6) {
  const positions=[],colors=[],uvs=[];
  const triangle=(a,b,c,shade)=>{for(const p of [a,c,b]){positions.push(...p);colors.push(shade,shade,shade);uvs.push(p[0]+.5,p[2]+.5);}};
  const leaf=(x,z,side,length,width)=>{
    const y=snow?.022:0,root=[x,y,z],tip=[x+side*length*.72,y+.032,z+length],dx=tip[0]-x,dz=length,n=Math.hypot(dx,dz),wx=dz/n*width,wz=-dx/n*width;
    const a=[x+wx,y,z+wz],b=[x-wx,y,z-wz],c=[x,y+.032,z],d=[x,y-.018,z];
    triangle(a,tip,c,1);triangle(c,tip,b,.87);triangle(b,tip,d,.50);triangle(d,tip,a,.60);triangle(a,c,b,.78);triangle(a,b,d,.55);
  };
  for(let i=0;i<pairs;i++)for(const side of [-1,1])leaf(0,-.23+i*.068,side,(snow?.165:.19)*(1-i*.075),snow?.032:.044);
  leaf(0,.13,0,snow?.12:.16,snow?.024:.032);
  const geometry=new THREE.BufferGeometry();geometry.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));geometry.setAttribute('color',new THREE.Float32BufferAttribute(colors,3));geometry.setAttribute('uv',new THREE.Float32BufferAttribute(uvs,2));geometry.computeVertexNormals();geometry.computeBoundingSphere();return geometry;
}
function makeSnowyBoughGeometry(radius,height,phase,snow=false) {
  const geometry=new THREE.ConeGeometry(radius,height,40,8, snow),p=geometry.attributes.position;
  for(let i=0;i<p.count;i++){
    const x=p.getX(i),y=p.getY(i),z=p.getZ(i),u=(y+height*.5)/height,a=Math.atan2(z,x),edge=1-u;
    const lobes=1+.072*Math.sin(a*11+phase)+.043*Math.cos(a*19-u*7+phase),droop=.045*height*edge*Math.sin(a*11+phase);
    p.setXYZ(i,x*lobes,y+droop,z*lobes);
  }
  geometry.computeVertexNormals();geometry.computeBoundingSphere();return geometry;
}

function makeDetailSurface(kind,size=256) {
  const canvas=document.createElement('canvas');canvas.width=canvas.height=size;const ctx=canvas.getContext('2d');ctx.fillStyle='#808080';ctx.fillRect(0,0,size,size);let state=kind.length*98761;
  const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  if(kind==='cloth'||kind==='knit'){
    const pitch=kind==='knit'?12:4;ctx.lineWidth=kind==='knit'?1.8:.7;
    for(let y=-pitch;y<size+pitch;y+=pitch)for(let x=-pitch;x<size+pitch;x+=pitch){ctx.strokeStyle='rgba(225,225,225,.27)';ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x+pitch*.46,y+pitch*.75);ctx.lineTo(x+pitch*.92,y);ctx.stroke();ctx.strokeStyle='rgba(24,24,24,.18)';ctx.beginPath();ctx.moveTo(x+1,y+2);ctx.lineTo(x+pitch*.46+1,y+pitch*.75+2);ctx.stroke();}
  }else if(kind==='leather'){
    for(let i=0;i<2200;i++){const gray=Math.floor(90+random()*80);ctx.fillStyle='rgba('+gray+','+gray+','+gray+',.21)';ctx.fillRect(random()*size,random()*size,.5+random()*1.2,.5+random());}
    ctx.strokeStyle='rgba(40,40,40,.11)';ctx.lineWidth=1;for(let i=0;i<14;i++){const y=random()*size;ctx.beginPath();ctx.moveTo(0,y);ctx.bezierCurveTo(size*.3,y+12,size*.6,y-10,size,y+2);ctx.stroke();}
  }else if(kind==='bark'||kind==='hair'){
    for(let x=-4;x<size+4;x+=3){ctx.strokeStyle='rgba('+(50+Math.floor(random()*90))+','+(50+Math.floor(random()*90))+',80,.30)';ctx.lineWidth=1;ctx.beginPath();ctx.moveTo(x,0);for(let y=8;y<=size;y+=8)ctx.lineTo(x+2*Math.sin(y*.06+x),y);ctx.stroke();}
  }else if(kind==='endgrain'){
    ctx.fillStyle='#b4a080';ctx.fillRect(0,0,size,size);for(let r=5;r<size;r+=6){ctx.strokeStyle='rgba(72,49,26,.22)';ctx.lineWidth=.8;ctx.beginPath();ctx.ellipse(size*.47,size*.53,r,r*.86,.15,0,Math.PI*2);ctx.stroke();}
  }
  const texture=new THREE.CanvasTexture(canvas);texture.name='nytree-'+kind;texture.wrapS=texture.wrapT=THREE.RepeatWrapping;texture.anisotropy=4;return texture;
}
function makeForestBoughGeometry(snow = false, sides = 6) {
  const sections = snow
    ? [[.10,.012,.010],[.22,.125,.042],[.41,.165,.061],[.61,.137,.055],[.79,.094,.044],[.93,.012,.010]]
    : [[0,.023,.021],[.18,.125,.061],[.39,.218,.087],[.61,.162,.074],[.78,.120,.061],[.91,.058,.038],[1,.005,.011]];
  const positions=[],colors=[],uvs=[],indices=[];
  const centerY = t => -.115*Math.sin(Math.PI*t)+.084*t*t;
  for(let row=0; row<sections.length; row++){
    const [t,width,depth]=sections[row];
    for(let side=0; side<sides; side++){
      const angle=2*Math.PI*side/sides, cosine=Math.cos(angle), sine=Math.sin(angle);
      const uneven=1+.10*Math.sin(t*17+angle*3);
      const x=cosine*width*uneven;
      const y=centerY(t)+(snow ? .041+.043*Math.sin(Math.PI*t) : 0)+sine*depth*uneven;
      positions.push(x,y,t);
      const shade=snow ? .91+.09*sine : .76+.19*sine+.047*Math.sin(row*1.83+side);
      colors.push(shade,shade,shade);
      uvs.push(.5+x*2,t);
      if(row<sections.length-1){
        const a=row*sides+side,b=row*sides+(side+1)%sides;
        indices.push(a,b,a+sides,b,b+sides,a+sides);
      }
    }
  }
  const last=(sections.length-1)*sides;
  for(let side=1;side<sides-1;side++)indices.push(0,side+1,side,last,last+side,last+side+1);
  const geometry=new THREE.BufferGeometry();
  geometry.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));
  geometry.setAttribute('color',new THREE.Float32BufferAttribute(colors,3));
  geometry.setAttribute('uv',new THREE.Float32BufferAttribute(uvs,2));
  geometry.setIndex(indices);
  geometry.computeVertexNormals();
  return geometry;
}

function makeSpruceNeedleGeometry() {
  const p=[],c=[],uv=[],indices=[],sections=[[-.28,.035],[-.19,.23],[-.10,.13],[0,.25],[.10,.14],[.21,.20],[.31,.10],[.43,.006]];
  sections.forEach(([z,width],i)=>{const y=.025*Math.sin(i*.55),height=.032+.025*Math.sin(i/7*Math.PI),points=[[-width,y,z],[0,y+height,z],[width,y,z],[0,y-height*.72,z]];points.forEach((v,j)=>{p.push(...v);const shade=[.76,1,.86,.48][j];c.push(shade,shade,shade);uv.push(v[0]*1.6+.5,(z+.3)*1.3);});if(i<sections.length-1)for(let j=0;j<4;j++){const a=i*4+j,b=a+4,next=i*4+(j+1)%4;indices.push(a,b,next,next,b,next+4);}});
  indices.push(0,1,2,0,2,3);const end=(sections.length-1)*4;indices.push(end,end+2,end+1,end,end+3,end+2);
  const geometry=new THREE.BufferGeometry();geometry.setAttribute('position',new THREE.Float32BufferAttribute(p,3));geometry.setAttribute('color',new THREE.Float32BufferAttribute(c,3));geometry.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));geometry.setIndex(indices);geometry.computeVertexNormals();geometry.computeBoundingSphere();return geometry;
}
function makeBranchSnowGeometry() {
  const geometry=new THREE.SphereGeometry(1,9,5),p=geometry.attributes.position;for(let i=0;i<p.count;i++){const x=p.getX(i),y=p.getY(i),z=p.getZ(i),r=1+.085*Math.sin(x*7+z*5)*Math.sin(z*9-y*4);p.setXYZ(i,x*r,y*(.94+.06*Math.cos(x*6)),z*r);}geometry.setAttribute('color',new THREE.Float32BufferAttribute(new Float32Array(p.count*3).fill(1),3));geometry.computeVertexNormals();return geometry;
}

function makeStorySparkTexture() {
  const canvas=document.createElement('canvas');canvas.width=canvas.height=64;
  const ctx=canvas.getContext('2d');ctx.fillStyle='#fff2c8';ctx.font='bold 48px monospace';ctx.textAlign='center';ctx.textBaseline='alphabetic';
  const metrics=ctx.measureText?.('*'),ascent=metrics?.actualBoundingBoxAscent??32,descent=metrics?.actualBoundingBoxDescent??0;
  ctx.shadowColor='#ffd88a';ctx.shadowBlur=1;ctx.fillText('*',32,32+(ascent-descent)/2);
  const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;return texture;
}

// The skyline opens above the village and frames the star. The angular
// coordinates continue around the valley for the wide and tracking cameras.
function makeAlpineRelief(maxTextureSize) {
  const clamp=(v,lo,hi)=>Math.max(lo,Math.min(hi,v));
  const smoothstep=(lo,hi,v)=>{
    const t=clamp((v-lo)/(hi-lo),0,1);
    return t*t*(3-2*t);
  };
  const high=[
    [-94,7.5],[-80,10],[-71,6.1],[-65,9.3],[-59,7.4],[-55,11.3],
    [-49,6.9],[-46,8.2],[-43,7.1],[-39,9.2],[-35,7.4],[-32,9.5],
    [-29.5,8.52],[-27,9.7],[-25.8,9.58],[-23.58,10.81],[-22.74,11.28],[-21.9,9.64],
    [-19,7.71],[-17.5,8.08],[-16,7.51],[-12.6,9.38],[-10.9,8.25],
    [-8,6.85],[-6.3,7.34],[-3.4,6.28],[.4,6.03],[3.3,6.17],
    [6,7.36],[8.2,7.2],[11.3,8.35],[13.2,7.5],[16,8.32],
    [17.5,9.86],[20,8.92],[21.5,9.58],[24,11.17],[25.4,10.26],
    [26.9,10.65],[29,8.69],[31.8,7.48],[35.8,10.47],[39,8.37],
    [42,9.11],[45,6.6],[48,7.8],[52,6.9],[56,10.9],[61,7.5],
    [66,8.96],[73,6.35],[78,10.2],[94,7.8]
  ];
  const distant=[
    [-94,7.8],[-74,6.1],[-69,9.3],[-62,7.4],[-56,8.5],[-48,9.7],
    [-45,7.2],[-38,8.4],[-34,10.6],[-29,7.4],[-24,7.1],[-20,8.7],
    [-17.2,9.68],[-15,8.15],[-12.4,8.52],[-9.5,7.6],[-5.7,9.05],
    [-3.1,7.6],[0,6.39],[3.6,7.51],[6.5,9.15],[9,8.42],[13,7.62],
    [16,9.42],[21,7.52],[29,7.82],[32.5,9.36],[35,8.24],[39,9.86],
    [43,8.86],[47,10.93],[52,7.37],[55,9.33],[64,8.22],[94,9.8]
  ];
  const foothills=[
    [-94,5],[-69,5.7],[-55,7.1],[-43,5.5],[-38,6.22],[-31,4.59],
    [-25,4.92],[-19.2,5.73],[-14,4.29],[-8.3,5.04],[-1.3,3.8],
    [6.8,4.58],[13,3.8],[19,5.5],[23.6,5.11],[30,6.15],
    [37,5.24],[45,6.27],[52,5.42],[65,7.2],[77,5.83],[94,6.32]
  ];
  // A small fixed lattice avoids reseeding the weather and makes resize free.
  const table=new Float32Array(256*256);
  let seed=341733;
  for(let i=0;i<table.length;i++){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    table[i]=seed/2147483648-1;
  }
  function noise(x,z){
    const i=Math.floor(x),j=Math.floor(z);
    const a=i&255,b=(i+1)&255,c=(j&255)<<8,d=((j+1)&255)<<8;
    const px=x-i,pz=z-j,u=px*px*(3-2*px),v=pz*pz*(3-2*pz);
    const p=table[c+a]*(1-u)+table[c+b]*u;
    return p+(table[d+a]*(1-u)+table[d+b]*u-p)*v;
  }

  const width=maxTextureSize>=3073?3073:1537,rows=154,lowRows=28,backRows=47;
  const atlasHeight=rows+lowRows+backRows;
  const pixels=new Uint8Array(width*atlasHeight*4);
  const height=new Float32Array(width*rows);
  const xyz=[],coords=[],faces=[];
  const span=164,du=span/(width-1);
  function range(profile,near,radius,run,lines,offset,columns,steps){
    const dz=run/(lines-1);
    // Warp the fall lines as they descend. Large ribs split into smaller
    // ravines; the finer erosion cuts across them at a steeper angle.
    for(let j=0;j<lines;j++){
      const d=j*dz,t=d/run;
      let segment=0;
      for(let i=0;i<width;i++){
        const u=i*du-span*.5;
        const bend=noise(u*.16,d*.074+13);
        const x=u+d*(bend*.39-.19)+.29*noise(u*.67,d*.35+3);
        while(segment+2<profile.length&&x>profile[segment+1][0])segment++;
        while(segment>0&&x<profile[segment][0])segment--;
        const a=profile[segment],b=profile[segment+1];
        const crest=a[1]+(b[1]-a[1])*(x-a[0])/(b[0]-a[0]);
        const s=x+.39*noise(x*.83,d*.29)+.056*noise(x*3.1,d*.73);
        const spur=.76*noise(s*.63,d*.21+31)+.39*noise(s*1.52,d*.51);
        const gully=Math.abs(noise(s*2.7+.17*d,d*.89+7))*.32
                   +Math.abs(noise(s*5.4-d*.59,d*1.8))*.147;
        const stone=noise(s*9.15+d*2.2,d*4.68)*.071;
        const rise=near?spur*.34+stone*.72:
          (spur*.76-gully*.79+stone+.12)*(.65+.37*Math.min(1,d));
        height[j*width+i]=crest+rise-(near?8.3:12.95)*t;
      }
    }

    // Bake both grazing-light directions and the snow mask. Horizontal
    // sweeps account for shadows cast across gullies by neighbouring spurs.
    for(let j=0;j<lines;j++){
      const row=j*width,px=(offset+j)*width*4;
      const back=Math.max(0,j-1)*width,front=Math.min(lines-1,j+1)*width;
      const dx=du*(radius-j*dz)/49;
      let west=-100,east=-100;
      for(let i=0;i<width;i++){
        const k=width-1-i;
        west=Math.max(west-.74*dx,height[row+i]);
        east=Math.max(east-.74*dx,height[row+k]);
        pixels[px+i*4]=Math.round(255*Math.exp(-2.95*(west-height[row+i])));
        pixels[px+k*4+1]=Math.round(255*Math.exp(-2.95*(east-height[row+k])));
      }
      for(let i=0;i<width;i++){
        const idx=row+i,p=px+i*4,h=height[idx];
        const left=Math.max(0,i-1),right=Math.min(width-1,i+1);
        const sx=(height[row+right]-height[row+left])/((right-left)*dx);
        const sz=(height[front+i]-height[back+i])/((front-back)/width*dz);
        const inv=1/Math.sqrt(1+sx*sx+sz*sz);
        const wide=(height[row+Math.min(width-1,i+7)]-height[row+Math.max(0,i-7)])/(14*dx);
        const flank=(sx*.49*inv+.51*wide/Math.sqrt(1+wide*wide));
        const crown=.44*inv;
        const dip=(height[row+left]+height[row+right]-2*h)/dx;
        pixels[p]=255*clamp((crown+.93*flank)*(.19+.81*pixels[p]/255),0,1);
        pixels[p+1]=255*clamp((crown-.93*flank)*(.19+.81*pixels[p+1]/255),0,1);
        pixels[p+2]=255*clamp(.65-.31*dip+.18*inv,0,1);
        // Accumulation on benches, high shoulders and the crest. Steep
        // exposures stay dark, with fine seams of wind-scoured rock.
        const snowLine=.79-.285*smoothstep(5.94,10.72,h)-.107*Math.max(0,1-j*.14);
        pixels[p+3]=255*smoothstep(snowLine-.145,snowLine+.094,inv+.048*dip);
      }
    }

    // Keep the high-frequency lighting in the mipmapped texture, and the
    // large-scale ridges in the depth buffer. One indexed draw for both ranges.
    for(let j=0;j<=steps;j++){
      const row=Math.round(j/steps*(lines-1));
      const r=radius-row*dz;
      for(let i=0;i<=columns;i++){
        const col=Math.round(i/columns*(width-1)),angle=(col*du-span*.5)/49;
        const h=height[row*width+col];
        xyz.push(Math.sin(angle)*r,h,-Math.cos(angle)*r);
        coords.push((col+.5)/width,(offset+row+.5)/atlasHeight);
        if(i&&j){
          const c=xyz.length/3-1,a=c-columns-2;
          faces.push(a,c-1,c,a,c,a+1);
        }
      }
    }
  }
  range(foothills,true,40,7,lowRows,rows,384,3);

  // The distant forest meets the pass in a broken line of fir tips.
  // Its silhouettes share the same buffers as the mountains.
  for(let i=0;i<3020;i++){
    const u=(i+.41*noise(i*2.37,63))/3020;
    const a=height[Math.round(u*(width-1))],theta=(u-.5)*span/49;
    const v=noise(i*5.7,19)*.5+.5,cluster=noise(u*116,5.3);
    const depth=i%2===0?.025:.48;
    const h=a-depth+.13+v*.59+.19*cluster;
    const w=.061+v*.106;
    const x=(40-depth)*Math.sin(theta),z=-(40-depth)*Math.cos(theta);
    const dx=Math.cos(theta)*w,dz=Math.sin(theta)*w;
    const n=xyz.length/3,lean=.042*noise(i*4.3,41);
    xyz.push(x-dx,h-1.04,z-dz,x+lean,h,z,x+dx,h-1.04,z+dz);
    coords.push(u,-1-v,u,-.09-v*.5,u,-1-v);
    faces.push(n,n+1,n+2);
  }
  // Submit the closest slopes first so they occlude the hidden valley floor.
  range(high,false,54,13,rows,0,768,8);
  range(distant,false,63,7.75,backRows,rows+lowRows,384,4);
  return {
    xyz:new Float32Array(xyz),coords:new Float32Array(coords),
    indices:new Uint16Array(faces),pixels,width,rows:atlasHeight
  };
}

// Bake alongside the rest of the village. Transfer the buffers, retaining
// the same terrain builder for browsers that disallow local workers.
function prepareAlps(limit){
  let worker,url,finish;
  const complete=data=>{
    if(worker){worker.terminate();worker=null;}
    if(url){URL.revokeObjectURL(url);url=null;}
    if(finish){finish(data);finish=null;}
  };
  const ready=new Promise(resolve=>{
    finish=resolve;
    const fallback=()=>complete(makeAlpineRelief(limit));
    try{
      const source=`onmessage=({data})=>{
        const mesh=(${makeAlpineRelief})(data);
        postMessage(mesh,[mesh.xyz.buffer,mesh.coords.buffer,mesh.indices.buffer,mesh.pixels.buffer]);
      };`;
      url=URL.createObjectURL(new Blob([source],{type:'text/javascript'}));
      worker=new Worker(url);
      worker.onmessage=event=>complete(event.data);
      worker.onerror=event=>{event.preventDefault();fallback();};
      worker.onmessageerror=fallback;
      worker.postMessage(limit);
    }catch{fallback();}
  });
  return {ready,cancel:()=>complete(null)};
}

function makeAlpinePass(data,sky){
  const geometry=new THREE.BufferGeometry();
  geometry.setAttribute('position',new THREE.BufferAttribute(data.xyz,3));
  geometry.setAttribute('uv',new THREE.BufferAttribute(data.coords,2));
  geometry.setIndex(new THREE.BufferAttribute(data.indices,1));
  const map=new THREE.DataTexture(data.pixels,data.width,data.rows,THREE.RGBAFormat);
  map.generateMipmaps=true;
  map.minFilter=THREE.LinearMipmapLinearFilter;
  map.magFilter=THREE.LinearFilter;
  map.needsUpdate=true;
  const peaks=new THREE.Mesh(geometry,makeAlpineMaterial(map,sky));
  peaks.renderOrder=12;
  peaks.name='alpine-pass';
  return peaks;
}

function makeAlpineMaterial(map,sky){
  const material=new THREE.ShaderMaterial({
    uniforms:{
      terrain:{value:map},noiseMap:sky.noiseMap,time:sky.time,moonDirection:sky.moonDirection,
      shellPosition:sky.shellPosition,shellColor:sky.shellColor,shellFlash:sky.shellFlash
    },
    side:THREE.DoubleSide,fog:false,toneMapped:false,
    vertexShader:`
      varying vec2 vTerrain;
      varying vec3 vAlps;
      void main(){
        vTerrain=uv;
        vAlps=position;
        gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);
      }`,
    fragmentShader:`
      uniform sampler2D terrain,noiseMap;
      uniform vec3 moonDirection,shellPosition,shellColor;
      uniform float time,shellFlash;
      varying vec2 vTerrain;
      varying vec3 vAlps;
      float mist(vec2 uv){return texture2D(noiseMap,uv/256.).r;}
      void main(){
        vec3 viewRay=normalize(vAlps-cameraPosition);
        vec4 field=texture2D(terrain,vTerrain,-.43);
        float h=vAlps.y;
        float range=length(vAlps.xz);
        float farSlope=smoothstep(40.,41.,range);
        float distant=smoothstep(54.,55.,range);
        float side=smoothstep(-.085,.085,moonDirection.x);
        float lit=mix(field.r,field.g,side);
        float moon=pow(max(0.,dot(viewRay,moonDirection)),31.);
        float summit=smoothstep(5.4,10.7,h);
        float ice=field.a*(.55+.45*summit);
        float shade=.56+.59*field.b;
        vec3 rock=vec3(.015,.033,.077)+vec3(.038,.063,.112)*lit;
        vec3 snow=vec3(.051,.093,.173)+vec3(.217,.293,.337)*lit;
        vec3 ridges=mix(rock,snow,ice)*shade;
        ridges*=.65+.35*summit;
        ridges+=vec3(.032,.068,.081)*moon*(.28+ice*.72);

        // Dark, wooded foreground slopes below the snow line.
        float u=vTerrain.x*164.;
        float grain=mist(vec2(u*9.5+h*1.83,h*5.7));
        ridges*=.87+.28*grain;
        float woodland=.16+.52*grain+.12*lit;
        if(vTerrain.y<0.)woodland=clamp(.64+.28*vTerrain.y,.0,1.);
        vec3 spurs=mix(vec3(.006,.015,.037),vec3(.015,.033,.066),woodland);
        vec3 mountain=mix(spurs,ridges,farSlope);

        // Inversion fog separates the flanks. Wind moves the mist
        // horizontally while the cliff and treeline stay in world space.
        float drift=u*.28-time*.022;
        float cloud=mist(vec2(drift,h*1.36+3.))+.4*mist(vec2(drift*2.7,h*3.86+time*.031));
        float low=1.-smoothstep(4.4,9.8,h+.97*(cloud-.68));
        float fog=mix(.11,.23,farSlope)+low*(.14+.48*farSlope)*(.74+.34*cloud);
        vec3 air=vec3(.039,.081,.155)+vec3(.028,.044,.057)*moon;
        mountain=mix(mountain,air,fog);
        vec3 highAir=mix(vec3(.039,.075,.149),vec3(.079,.141,.231),summit);
        mountain=mix(mountain,highAir,.68*distant);
        float vapor=exp(-pow(abs(h-5.5+.51*(cloud-.7)),2.)*.52)*smoothstep(.41,1.29,cloud);
        mountain+=vec3(.013,.026,.043)*vapor*(.43+.57*farSlope);
        if(shellFlash>.001){
          vec3 burst=normalize(shellPosition-cameraPosition);
          float bounce=pow(max(0.,dot(viewRay,burst)),51.);
          mountain+=shellColor*(shellFlash*bounce*(.024+.072*ice*farSlope));
        }
        gl_FragColor=vec4(mountain,1.);
        #include <colorspace_fragment>
      }`
  });
  material.addEventListener('dispose',()=>map.dispose());
  return material;
}

// Random once per scene; no time-dependent terrain noise or frame-to-frame jitter.
function createSnowLandscape(seed) {
  let state=seed>>>0;const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  const drifts=[];
  for(let i=0;i<13;i++)drifts.push({x:-23+random()*46,z:-21+random()*29,rx:1.8+random()*3.8,rz:1.2+random()*3.0,angle:random()*Math.PI,height:.10+random()*.31});
  for(let i=0;i<4;i++)drifts.push({x:-7+i*4.3+(random()-.5)*1.1,z:routeBaseZ+(random()-.5)*.7,rx:.95+random()*1.25,rz:.85+random()*.55,angle:(random()-.5)*.5,height:.055+random()*.12});
  const ox=random()*230,oz=random()*230;
  return {seed,drifts,rateAt:(x,z)=>.55+1.05*valueNoise(x*.28+ox,z*.24+oz),heightAt(x,z){
    let height=0;for(const d of drifts){const dx=x-d.x,dz=z-d.z,c=Math.cos(d.angle),s=Math.sin(d.angle),u=(dx*c+dz*s)/d.rx,v=(-dx*s+dz*c)/d.rz;height+=d.height*Math.exp(-1.7*(u*u+v*v));}
    const shelter=1-smoothstep(2.0,3.8,Math.hypot(x,z));
    return (height+(valueNoise(x*.23+ox,z*.19+oz)-.5)*.085)*(1-shelter*.85);
  }};
}

function makeCraftSnowMicroTexture() {
  const canvas=document.createElement('canvas'),size=512;canvas.width=canvas.height=size;const ctx=canvas.getContext('2d');ctx.fillStyle='rgb(128,128,128)';ctx.fillRect(0,0,size,size);
  let state=0x534e4f57;const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  for(let i=0;i<90;i++){
    const y=random()*size,start=random()*size,span=70+random()*230,wave=4+random()*12,gray=Math.round(120+random()*16);ctx.strokeStyle=`rgba(${gray},${gray},${gray},.32)`;ctx.lineWidth=.7+random()*1.8;
    for(const dx of [-size,0,size])for(const dz of [-size,0,size]){ctx.beginPath();ctx.moveTo(start+dx,y+dz);ctx.bezierCurveTo(start+dx+span*.3,y+dz+wave,start+dx+span*.7,y+dz-wave,start+dx+span,y+dz);ctx.stroke();}
  }
  for(let i=0;i<18000;i++){
    const x=random()*size,y=random()*size,r=.2+random()*.85,gray=Math.round(101+random()*54);ctx.fillStyle=`rgba(${gray},${gray},${gray},.48)`;
    for(const dx of [-size,0,size])for(const dy of [-size,0,size]){if(x+dx+r<0||x+dx-r>size||y+dy+r<0||y+dy-r>size)continue;ctx.beginPath();ctx.arc(x+dx,y+dy,r,0,Math.PI*2);ctx.fill();}
  }
  const texture=new THREE.CanvasTexture(canvas);texture.wrapS=texture.wrapT=THREE.RepeatWrapping;texture.repeat.set(12,14);texture.anisotropy=8;return texture;
}

function makeCraftFootprintTexture() {
  const canvas=document.createElement('canvas');canvas.width=128;canvas.height=256;const ctx=canvas.getContext('2d');ctx.translate(64,128);
  const sole=()=>{ctx.beginPath();ctx.moveTo(-24,-105);ctx.bezierCurveTo(-42,-101,-47,-69,-42,-29);ctx.bezierCurveTo(-35,3,-37,20,-34,35);ctx.lineTo(-31,96);ctx.quadraticCurveTo(0,116,31,96);ctx.lineTo(34,35);ctx.bezierCurveTo(37,20,35,3,42,-29);ctx.bezierCurveTo(47,-69,42,-101,24,-105);ctx.quadraticCurveTo(0,-112,-24,-105);ctx.closePath();};
  sole();const fill=ctx.createLinearGradient(-46,0,46,0);fill.addColorStop(0,'rgba(226,237,240,.12)');fill.addColorStop(.15,'rgba(133,153,163,.48)');fill.addColorStop(.4,'rgba(175,193,201,.32)');fill.addColorStop(.78,'rgba(192,207,214,.27)');fill.addColorStop(1,'rgba(232,242,245,.15)');ctx.fillStyle=fill;ctx.fill();
  ctx.strokeStyle='rgba(236,245,246,.37)';ctx.lineWidth=3.5;ctx.stroke();ctx.save();ctx.clip();ctx.lineCap='round';ctx.lineJoin='round';
  for(let i=0;i<6;i++){const y=-86+i*24;ctx.beginPath();ctx.moveTo(-30,y+6);ctx.lineTo(-9,y-3);ctx.lineTo(0,y+5);ctx.lineTo(9,y-3);ctx.lineTo(30,y+6);ctx.strokeStyle='rgba(103,128,140,.43)';ctx.lineWidth=4.1;ctx.stroke();ctx.translate(0,2);ctx.strokeStyle='rgba(225,238,243,.40)';ctx.lineWidth=2.1;ctx.stroke();ctx.translate(0,-2);}
  ctx.strokeStyle='rgba(116,140,152,.42)';ctx.lineWidth=5;ctx.strokeRect(-23,57,46,35);ctx.strokeStyle='rgba(227,238,242,.40)';ctx.lineWidth=2;ctx.beginPath();ctx.moveTo(-19,68);ctx.lineTo(19,68);ctx.moveTo(-19,80);ctx.lineTo(19,80);ctx.stroke();
  ctx.restore();const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;texture.anisotropy=8;return texture;
}

function makeChimneyMask() {
  const size = 64;
  const pixels = new Uint8Array(size * size * 4);
  for (let row = 0; row < size; row++) {
    for (let col = 0; col < size; col++) {
      const x = (col + .5) * 2 / size - 1;
      const y = (row + .5) * 2 / size - 1;
      const cloud = valueNoise(x * 2.6 + 19, y * 2.6 + 38);
      const wisps = valueNoise(x * 6.6 + 41, y * 6.6 + 13);
      const radius = Math.hypot(x, y);
      const edge = 1 - smoothstep(.42, .97, radius);
      const density = (.18 + .64 * cloud + .18 * wisps) * edge * edge;
      const offset = 4 * (row * size + col);
      pixels.set([255, 255, 255, Math.round(255 * density)], offset);
    }
  }
  const texture = new THREE.DataTexture(pixels, size, size);
  texture.minFilter = texture.magFilter = THREE.LinearFilter;
  texture.needsUpdate = true;
  return texture;
}

function addCabinGlassFrost(material) {
  material.onBeforeCompile = shader => {
    shader.vertexShader = 'varying vec2 vCabinPaneUV;\n' + shader.vertexShader
      .replace('#include <uv_vertex>', '#include <uv_vertex>\nvCabinPaneUV = uv;');
    shader.fragmentShader = 'varying vec2 vCabinPaneUV;\n' + shader.fragmentShader
      .replace('#include <emissivemap_fragment>', `#include <emissivemap_fragment>
vec2 paneEdge = min(vCabinPaneUV, 1.0 - vCabinPaneUV);
float paneBorder = min(paneEdge.x * 1.16, paneEdge.y);
float frostVeins = .5+.5*sin(vCabinPaneUV.x * 84.0 + sin(vCabinPaneUV.y * 62.0) * 2.8);
float frost = 1.0 - smoothstep(.022, .11 + .038 * frostVeins, paneBorder);
float bottomFrost = 1.0 - smoothstep(.065,.24,vCabinPaneUV.y);
frost = max(frost, bottomFrost * .66);
totalEmissiveRadiance += mix(vec3(.21,.085,.027),vec3(.46,.53,.60),frost) * .25;
diffuseColor.a = mix(diffuseColor.a, .67, frost);
`);
  };
  material.customProgramCacheKey = () => 'nytree-cabin-glass-frost-v1';
}

function makeCabinCurtain() {
  const geometry = new THREE.PlaneGeometry(1, 1, 14, 12);
  const position = geometry.attributes.position;
  const colors = new Float32Array(position.count * 3);
  for (let i = 0; i < position.count; i++) {
    const x = position.getX(i);
    const y = position.getY(i);
    const u = x + .5;
    const tuck = 1 - .35 * Math.sin((.5 - y) * Math.PI);
    const fold = Math.cos(u * Math.PI * 8);
    position.setXYZ(i, (x + .5) * tuck - .5, y + .014 * fold * (.5 - y), .12 * fold);
    const shade = .64 + .20 * fold;
    colors.set([shade * 1.18, shade, shade * .87], i * 3);
  }
  geometry.setAttribute('color', new THREE.BufferAttribute(colors, 3));
  geometry.computeVertexNormals();
  return geometry;
}

function shadeLanternGlass(material) {
  material.onBeforeCompile = shader => {
    shader.vertexShader = 'varying vec2 vLanternFaceUV;\n' + shader.vertexShader
      .replace('#include <uv_vertex>', '#include <uv_vertex>\nvLanternFaceUV = uv;');
    shader.fragmentShader = 'varying vec2 vLanternFaceUV;\n' + shader.fragmentShader
      .replace('#include <emissivemap_fragment>', `#include <emissivemap_fragment>
vec2 fromFlame = (vLanternFaceUV - vec2(.5,.42)) * vec2(2.35,1.85);
float core = exp(-dot(fromFlame, fromFlame) * 1.7);
float glassEdge = smoothstep(.02,.17,min(vLanternFaceUV.y,1.0-vLanternFaceUV.y));
totalEmissiveRadiance *= .36 + .33 * glassEdge + .46 * core;
totalEmissiveRadiance += vec3(.23,.12,.045) * core;
`);
  };
  material.customProgramCacheKey = () => 'nytree-street-lantern-glass-v1';
}

const CABIN_GARLAND_MAP_WIDTH = 64;

function makeCabinGarlandMap(cabinCount) {
  // Each house has one row of fixed lamp positions and one of live RGB values.
  const pixels = new Float32Array(CABIN_GARLAND_MAP_WIDTH * cabinCount * 2 * 4);
  const texture = new THREE.DataTexture(pixels, CABIN_GARLAND_MAP_WIDTH, cabinCount * 2, THREE.RGBAFormat, THREE.FloatType);
  texture.minFilter = texture.magFilter = THREE.NearestFilter;
  texture.generateMipmaps = false;
  return texture;
}

function attachCabinGarlandLighting(material, texture, profile) {
  material.onBeforeCompile = shader => {
    shader.uniforms.winterCabinGarlandMap = {value: texture};
    shader.uniforms.winterCabinInverse = {value: profile.inverse};
    shader.uniforms.winterCabinEaves = {value: profile.eaves};
    shader.uniforms.winterCabinLightRow = {value: profile.row};
    shader.uniforms.winterCabinLightFront = {value: profile.front};
    shader.vertexShader = `
uniform mat4 winterCabinInverse;
varying vec3 vWinterCabinLocal;
` + shader.vertexShader.replace('#include <worldpos_vertex>', `#include <worldpos_vertex>
vWinterCabinLocal = (winterCabinInverse * modelMatrix * vec4(transformed,1.0)).xyz;
`);
    shader.fragmentShader = `
uniform highp sampler2D winterCabinGarlandMap;
uniform mat4 winterCabinInverse;
uniform vec4 winterCabinEaves;
uniform int winterCabinLightRow;
uniform float winterCabinLightFront;
varying vec3 vWinterCabinLocal;
` + shader.fragmentShader.replace('#include <lights_fragment_end>', `#include <lights_fragment_end>
vec3 cabinPoint = vWinterCabinLocal;
// Painted lanterns by the entrance: bake their short throw in cabin space.
vec3 porchDelta = vec3(abs(cabinPoint.x) - .682, cabinPoint.y - 2.04, cabinPoint.z - winterCabinLightFront + .19);
float porchDist = dot(porchDelta,porchDelta);
float porchLight = max(0.0,1.0-porchDist*.62);
reflectedLight.directDiffuse += material.diffuseColor * vec3(.39,.173,.044) * porchLight*porchLight/(.116+porchDist);
vec2 attic = vec2(cabinPoint.x,cabinPoint.y-winterCabinEaves.y+1.36);
float halo = max(0.0,1.0-dot(attic,attic)*1.12);
float facing = max(0.0,1.0-abs(cabinPoint.z-winterCabinLightFront+.32)*3.0);
reflectedLight.directDiffuse += material.diffuseColor * vec3(1.38,.68,.19)*halo*halo*facing;
float halfSpan = winterCabinEaves.x;
float eaveHeight = winterCabinEaves.y - abs(cabinPoint.x) * winterCabinEaves.z;
int bulbCount = int(winterCabinEaves.w);
// Skip the rear, the lower facade and surfaces far from the roof line.
if (abs(cabinPoint.x) < halfSpan + .63 && abs(cabinPoint.y - eaveHeight) < .82 &&
    abs(cabinPoint.z - winterCabinLightFront) < .64) {
  vec3 cabinNormal = mat3(winterCabinInverse) * transformNormalByInverseViewMatrix(geometryNormal, viewMatrix);
  float cableProgress = clamp(cabinPoint.x / (2.0 * halfSpan) + .5, 0.0, 1.0);
  int nearest = int(floor(cableProgress * float(bulbCount - 1) + .5));
  vec3 cabinIrradiance = vec3(0.0);
  for (int neighbor = -3; neighbor <= 3; neighbor++) {
    int index = nearest + neighbor;
    if (index < 0 || index >= bulbCount) continue;
    vec3 bulbPosition = texelFetch(winterCabinGarlandMap, ivec2(index,winterCabinLightRow), 0).xyz;
    vec3 delta = bulbPosition - cabinPoint;
    float distance2 = dot(delta,delta);
    float edge = max(0.0, 1.0 - distance2 / .39);
    float visible = max(0.0, dot(cabinNormal, delta) * inversesqrt(max(distance2,.0001)));
    vec3 bulbColor = texelFetch(winterCabinGarlandMap, ivec2(index,winterCabinLightRow+1), 0).rgb;
    cabinIrradiance += bulbColor * (visible * edge * edge / (.038 + distance2));
  }
  reflectedLight.directDiffuse += cabinIrradiance * BRDF_Lambert(material.diffuseColor) * .19;
}
`);
  };
  material.customProgramCacheKey = () => 'nytree-cabin-bulb-irradiance-v2';
}

function makeTreeTopperGeometry() {
  const positions = [], colors = [];
  const outline = Array.from({length:10}, (_,i) => {
    const radius = i % 2 === 0 ? .49 : .216;
    const angle = Math.PI / 2 + i * Math.PI / 5;
    return new THREE.Vector2(Math.cos(angle) * radius, Math.sin(angle) * radius);
  });
  const geometry = new THREE.BufferGeometry();
  const tint = new THREE.Color();
  const ring = (scale, depth) => outline.map(({x,y}) => [x*scale,y*scale,depth]);
  const triangle = (a,b,c,shade,side=1) => {
    tint.setHex(shade);
    for (const point of side === 1 ? [a,b,c] : [a,c,b]) {
      positions.push(...point);
      colors.push(tint.r,tint.g,tint.b);
    }
  };
  const strip = (outer, inner, side, shades) => {
    for (let i=0; i<outline.length; i++) {
      const next=(i+1)%outline.length, shade=shades[i%shades.length];
      triangle(outer[i],outer[next],inner[next],shade,side);
      triangle(outer[i],inner[next],inner[i],shade,side);
    }
  };

  const front = ring(1,.041), back = ring(1,-.041);
  strip(back,front,1,[0xfce5ba]);
  for (const side of [1,-1]) {
    strip(side===1 ? front : back,ring(.88,.117*side),side,[0xfff3d6,0xddab68]);
  }
  const frameVertices = positions.length/3;
  for (const side of [1,-1]) {
    const setting = ring(.88,.117*side);
    // The outer facets climb from the metal bezel to a raised crown.
    const crown = outline.map(({x,y},i) => [x*(i%2===0?.44:.68),y*(i%2===0?.44:.68),.195*side]);
    strip(setting,crown,side,[0xffddac,0xf4e4d1,0xffe5c2,0xd9c7b2]);
    for (let i=0; i<crown.length; i++) {
      triangle(crown[i],crown[(i+1)%crown.length],[0,0,.211*side],i%2===0?0xfcf4e7:0xffe7c4,side);
    }
  }
  geometry.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));
  geometry.setAttribute('color',new THREE.Float32BufferAttribute(colors,3));
  geometry.addGroup(0,frameVertices,0);
  geometry.addGroup(frameVertices,positions.length/3-frameVertices,1);
  geometry.computeVertexNormals();
  return geometry;
}

function makeTopperCrystalMaterial() {
  const material = new THREE.MeshPhysicalMaterial({
    color:0xffedcb,vertexColors:true,metalness:.31,roughness:.18,
    clearcoat:.86,clearcoatRoughness:.16,iridescence:.38,
    iridescenceIOR:1.42,iridescenceThicknessMinimum:155,iridescenceThicknessMaximum:340,
    envMapIntensity:1.65,emissive:0xffb94c,emissiveIntensity:.31,
  });
  // Compact reflection lobes pick up cool sky and warm lower lights on the cut
  // faces. The view vector moves the glints with the camera across real facets.
  material.onBeforeCompile = shader => {
    shader.fragmentShader = shader.fragmentShader.replace('#include <lights_fragment_end>',`#include <lights_fragment_end>
vec3 topperReflection = reflect(-geometryViewDir, geometryNormal);
vec3 topperSky = mat3(viewMatrix) * normalize(vec3(.76,.35,.54));
vec3 topperWarm = mat3(viewMatrix) * normalize(vec3(-.48,-.35,.80));
float topperCoolGlint = pow(max(0.0,dot(topperReflection,topperSky)),60.0);
float topperWarmGlint = pow(max(0.0,dot(topperReflection,topperWarm)),36.0);
reflectedLight.indirectSpecular += vec3(.36,.66,1.0) * topperCoolGlint * 1.03
                              + vec3(1.0,.67,.32) * topperWarmGlint * 1.53;
`);
  };
  material.customProgramCacheKey = () => 'nytree-topper-crystal-v1';
  return material;
}



class WinterBloomPass {
  constructor() {
    this.enabled=true;
    this.needsSwap=false;
    const options={type:THREE.HalfFloatType,depthBuffer:false};
    this.bright=new THREE.WebGLRenderTarget(1,1,options);
    this.bright.texture.generateMipmaps=true;
    this.bright.texture.minFilter=THREE.LinearMipmapLinearFilter;
    this.glow=new THREE.WebGLRenderTarget(1,1,options);
    this.extract=new ShaderPass(LuminosityHighPassShader);
    this.extract.uniforms.luminosityThreshold.value=WINTER_LIGHTING.bloomThreshold;
    this.extract.uniforms.smoothWidth.value=.01;
    this.blur=new ShaderPass({
      uniforms:{tDiffuse:{value:null},texel:{value:new THREE.Vector2()},strength:{value:WINTER_LIGHTING.bloomStrength},radius:{value:WINTER_LIGHTING.bloomRadius}},
      vertexShader:LuminosityHighPassShader.vertexShader,
      fragmentShader:`
        uniform sampler2D tDiffuse;
        uniform vec2 texel;
        uniform float strength, radius;
        varying vec2 vUv;
        vec3 lobe(float lod,float weight){
          vec2 d=texel*exp2(lod)*.5;
          vec3 a=textureLod(tDiffuse,vUv+d,lod).rgb+textureLod(tDiffuse,vUv-d,lod).rgb;
          vec3 b=textureLod(tDiffuse,vUv+vec2(d.x,-d.y),lod).rgb+textureLod(tDiffuse,vUv+vec2(-d.x,d.y),lod).rgb;
          return .25*(a+b)*mix(weight,1.2-weight,radius);
        }
        void main(){
          vec3 glow=lobe(.7,1.0)+lobe(2.0,.8)+lobe(3.4,.6)+lobe(4.7,.4)+lobe(6.0,.2);
          gl_FragColor=vec4(glow*strength,1.0);
        }`
    });
  }
  setSize(width,height) {
    const w=Math.max(1,Math.round(width*.325)),h=Math.max(1,Math.round(height*.325));
    this.bright.setSize(w,h);this.glow.setSize(w,h);
    this.blur.uniforms.texel.value.set(1/w,1/h);
  }
  render(renderer,write,sceneColor) {
    this.extract.render(renderer,this.bright,sceneColor);
    this.blur.render(renderer,this.glow,this.bright);
  }
  dispose() {
    this.extract.dispose();this.blur.dispose();
    this.bright.dispose();this.glow.dispose();
  }
}


const cupRadius=y=>.084+.067*(y-.562);

// One indexed skin per courtyard visitor. Profiles and paths are sampled
// only at construction. Rest-pose coordinates are local to the character.
function courtyardSkin(name, material) {
  const xyz=[], rgb=[], weights=[], joints=[], triangles=[], bones=[];
  const joint=(label,pivot,parent=null)=>{
    const bone=new THREE.Bone();
    bone.name=label;
    bone.position.set(...pivot);
    bone.rest=bone.position.clone();
    if(parent){bone.position.sub(parent.rest);parent.add(bone);}
    bone.slot=bones.length;bones.push(bone);
    return bone;
  };
  const root=joint('root',[0,0,0]);
  const colors=new Map();
  function vertex(b,x,y,z,tint,weight=1,other=b.parent) {
    xyz.push(x,y,z);
    if(!colors.has(tint))colors.set(tint,new THREE.Color(tint));
    const c=colors.get(tint);
    // Soft contact shading in the folds, under the chin and at ground level.
    const linen = tint===0xfffdf6;
    const occlusion = linen ? .16*Math.exp(-((y-.91)**2)/.012)*Math.max(0,z)*2
      +.22*(1-smoothstep(.02,.2,y))+.11*smoothstep(.09,.34,-z) : 0;
    rgb.push(c.r*(1-occlusion),c.g*(1-occlusion*.87),c.b*(1-occlusion*.62));
    weights.push(weight,1-weight,0,0);
    joints.push(b.slot,other?.slot??0,0,0);
  }
  function stitch(base,rows,sides){
    for(let i=0;i<rows;i++)for(let j=0;j<sides;j++){
      const a=base+i*sides+j,b=base+i*sides+(j+1)%sides;
      triangles.push(a,b,a+sides,b,b+sides,a+sides);
    }
  }
  // Each ring specifies height, half-width, depth centre and half-depth.
  function loft(b,color,rings,sides=24,blend=null,shape=null){
    // Interpolate in height rather than radius to keep a narrow neck stable.
    if(sides>=20){
      const dense=[];
      for(let i=0;i<rings.length-1;i++){
        const a=rings[i],b=rings[i+1],p=rings[Math.max(0,i-1)],q=rings[Math.min(i+2,rings.length-1)];
        const mid=a.map((v,k)=>.5*(v+b[k])+.125*(b[0]-a[0])*
          ((b[k]-p[k])/(b[0]-p[0])-(q[k]-v)/(q[0]-a[0])));
        dense.push(a,mid);
      }
      rings=dense.concat([rings.at(-1)]);
    }
    const start=xyz.length/3;
    for(const ring of rings){
      const [y,w,z,d,x=0]=ring;
      for(let j=0;j<sides;j++){
        const a=j*2*Math.PI/sides,front=Math.cos(a);
        const tint=typeof color==='function'?color(y,front,j):color;
        const vx=x+Math.sin(a)*w;
        if(shape)shape(vertex,ring,vx,front);
        else vertex(b,vx,y,z+front*d,tint,blend?blend(y):1);
      }
    }
    stitch(start,rings.length-1,sides);
  }
  function oval(b,color,x,y,z,w,h,d,n=12,tilt=0){
    const rows=Math.max(6,Math.floor(n*.65)),base=xyz.length/3;
    for(let i=0;i<=rows;i++){
      const a=Math.PI*(i/rows-.5),r=Math.cos(a);
      for(let j=0;j<n;j++){
        const phi=Math.PI*2*j/n;
        const dx=r*w*Math.sin(phi),dz=r*d*Math.cos(phi);
        vertex(b,x+dx*Math.cos(tilt)+dz*Math.sin(tilt),y+h*Math.sin(a),
          z+dz*Math.cos(tilt)-dx*Math.sin(tilt),color);
      }
    }
    stitch(base,rows,n);
  }
  function path(b,color,points,radii,sides=8,steps=(points.length-1)*3,grip=null){
    const base=xyz.length/3;
    const curve=new THREE.CatmullRomCurve3(points.map(p=>new THREE.Vector3(...p)));
    const frames=curve.computeFrenetFrames(steps,false);
    const p=new THREE.Vector3();
    for(let i=0;i<=steps;i++){
      const u=i/steps,f=u*(points.length-1),k=Math.min(points.length-2,Math.floor(f));
      const r=THREE.MathUtils.lerp(radii[k],radii[k+1],f-k);
      const center=curve.getPoint(u);
      const tint=typeof color==='function'?color(u):color;
      for(let j=0;j<sides;j++){
        const a=Math.PI*2*j/sides;
        p.copy(center).addScaledVector(frames.normals[i],r*Math.cos(a))
          .addScaledVector(frames.binormals[i],r*Math.sin(a));
        // Blend across the elbow, keeping shoulder and wrist on their own pivots.
        if(grip && u<.23)vertex(b,p.x,p.y,p.z,color,smoothstep(0,.23,u));
        else if(grip)vertex(b,p.x,p.y,p.z,color,1-smoothstep(.23,.93,u),grip);
        else vertex(b,p.x,p.y,p.z,tint);
      }
    }
    stitch(base,steps,sides);
  }
  // The seated pose has a closed grip. Continue the arm rings right around
  // the cup so the fingers grow out of the palm without four tube seams.
  function cupPaw(arm,cup,side){
    const start=xyz.length/3,half=24,n=2*half,fur=0xfffdf6;
    const mid=.716-side*.020;
    // Centre, transverse and vertical radii, yaw and pitch of each section.
    // The inside of the elbow turns gradually, leaving room to lift the cup.
    const sections=[
      [.24,.94,-.009,0,0,.58,-.74],
      [.262,.917,.023,.065,.064,.57,-.74],
      [.29,.887,.062,.084,.084,.53,-.73],
      [.318,.847,.111,.094,.094,.46,-.70],
      [.343,.803,.164,.098,.095,.37,-.64],
      [.367,.763,.222,.099,.094,.24,-.52],
      [.379,.736,.279,.098,.092,.09,-.31],
      [.378,.722,.333,.096,.091,-.13,-.12],
      [.366,.716,.388,.093,.088,-.36,-.04],
      [.341,.714,.434,.089,.084,-.64,.01],
      [.303,.715,.476,.083,.079,-.85,.03],
      [.257,.717,.511,.074,.074,-1,.05],
      [.211,.719,.54,.066,.074,-1.06,.05],
      [.174,.721,.562,.059,.076,-1.08,.05],
      [.143,.722,.58,.047,.078,-1.07,.035]
    ];
    for(let i=0;i<sections.length;i++){
      const [x,y,z,w,h,yaw,pitch]=sections[i];
      const c=Math.cos(yaw),d=Math.sin(yaw),sp=Math.sin(pitch);
      const flex=smoothstep(5,13,i);
      for(let j=0;j<n;j++){
        const a=Math.PI*(j/half-.5),u=w*Math.cos(a),v=h*Math.sin(a)*side;
        const px=side*(x+u*c-v*sp*d),py=y+v*Math.cos(pitch)+flex*(mid-.722);
        const pz=z-u*d-v*sp*c;
        if(i<4)vertex(arm,px,py,pz,fur,smoothstep(0,4,i));
        else vertex(arm,px,py,pz,fur,1-flex,cup);
      }
    }
    // At the knuckles redistribute the samples evenly between four pads.
    // Pinch the three folds towards the tips, retaining a soft web at the base.
    const tipOffset=[.021,.006,.004,.012],rows=12;
    for(let i=0;i<=rows;i++){
      const t=i/rows,fold=smoothstep(.015,.48,t);
      const cap=Math.max(0,(t-.66)/.34)*Math.PI/2;
      for(let j=0;j<n;j++){
        if(i===rows&&j>half)break;
        const f=1-Math.abs(j-half)/half;
        const q=4*(side>0?f:1-f),k=Math.min(3,Math.floor(q));
        // Even angular spacing on each rounded fingertip.
        const v=2*(q-k)-1,arc=Math.PI*v/2,round=Math.cos(arc);
        const height=k+.5+.5*Math.sin(arc);
        const edge=Math.min(height,4-height),outer=Math.sqrt(1-Math.max(0,1-2*edge)**2);
        const y=mid+.071*THREE.MathUtils.lerp(-Math.cos(Math.PI*q/4),(height-2)*.5,smoothstep(0,.38,t))
          +(.002-side*.0035)*Math.sin(t*Math.PI*.75);
        const radius=cupRadius(y),base=.93*(1-Math.min(t/.66,1));
        const neighbor=clamp(k+Math.sign(v),0,3);
        const tip=THREE.MathUtils.lerp(tipOffset[k],tipOffset[neighbor],.5*v**4)+.0015*v*v;
        const angle=base+Math.min(1,t/.66)*(tip+.017*(1-round*Math.sin(cap)))/(radius+.017);
        const bulge=THREE.MathUtils.lerp(.033,.0165,smoothstep(.05,.6,t));
        const face=j<half?1:-1;
        const spread=THREE.MathUtils.lerp(Math.sin(Math.PI*f),outer*(.32+.68*round),fold);
        const r=radius+bulge+.0003+face*bulge*spread*Math.cos(cap);
        vertex(cup,side*r*Math.sin(angle),y,.531+r*Math.cos(angle),fur);
        const crease=fold*(1-round)*outer;
        const shade=.26*crease+.22*(1-smoothstep(.001,.018,r-radius));
        for(let c=1;c<=3;c++)rgb[rgb.length-c]*=1-shade;
      }
    }
    // Relax just the junction of the palm and the knuckles in the bind pose.
    const jointStart=3*(start+(sections.length-3)*n),stride=n*3;
    for(let pass=0;pass<3;pass++){
      const span=xyz.slice(jointStart-stride,jointStart+7*stride);
      for(let i=0;i<6*stride;i++)xyz[jointStart+i]=.25*(span[i]+2*span[i+stride]+span[i+2*stride]);
    }
    stitch(start,sections.length+rows-1,n);
    // Front and back share their final edge, including the tip normals.
    const last=start+(sections.length+rows)*n;
    for(let j=0;j<n;j++){
      const k=(j+1)%n,a=last-n+j,b=last-n+k;
      triangles.push(a,b,last+Math.min(j,n-j),b,last+Math.min(k,n-k),last+Math.min(j,n-j));
    }
    // Short opposing thumb, tucked behind the vessel.
    finger(cup,[[side*.175,mid+.024,.55],[side*.132,mid+.037,.531],
      [side*.109,mid+.046,.483],[side*.084,mid+.048,.449]],.025);
  }
  // One connected surface per arm. The finger roots share edges with the
  // palm and the thumb grows out of an opening in its side.
  function forepaw(arm,side,fingers){
    const waving=side<0,angle=1.42,fur=0xfffdf6;
    const elbow=joint('elbow'+side,[side*.512,.892,.035],arm);
    elbow.rotation.set(0,0,-side*angle,'ZXY');
    const sn=Math.sin(angle),cs=Math.cos(angle);
    const wrist=joint(waving?'waving-paw':'resting-paw',
      [elbow.rest.x+side*.194*sn,elbow.rest.y+.194*cs,.064],elbow);
    wrist.position.set(0,.194,.029);
    wrist.rotation.order='ZXY';
    const base=xyz.length/3,firstFace=triangles.length;
    const ring=(size,point)=>Array.from({length:size},(_,j)=>point(j));
    const join=(a,b,opening=false)=>{
      for(let j=0;j<a.length;j++){
        if(opening && j>=11 && j<15)continue;
        const k=(j+1)%a.length;
        triangles.push(a[j],a[k],b[j],a[k],b[k],b[j]);
      }
    };
    const close=(loop,center)=>{
      for(let i=0;i<loop.length;i++)triangles.push(loop[i],loop[(i+1)%loop.length],center);
    };
    // Distance along the limb from the elbow, radius and depth.
    const sections=[
      [-.256,.055,.052],[-.222,.087,.085],[-.176,.099,.098],[-.123,.102,.098],
      [-.073,.096,.094],[-.037,.093,.091],[0,.091,.088],[.037,.088,.085],
      [.073,.084,.082],[.116,.079,.077],[.156,.071,.071],[.194,.065,.063],
      [.221,.074,.059],[.254,.088,.054],[.28,.092,.045],[.299,.09,.032]
    ];
    const point=(bone,u,v,z,weight=1,shade=0)=>{
      const index=xyz.length/3;
      vertex(bone,wrist.rest.x+side*(v*sn-u*cs),wrist.rest.y+v*cs+u*sn,wrist.rest.z+z,fur,weight);
      if(shade)for(let k=index*3;k<index*3+3;k++)rgb[k]*=1-shade;
      return index;
    };
    const loops=sections.map(([d,w,h],row)=>ring(28,j=>{
      if(row===13 && j>11 && j<15)return null;
      const a=(j-6)*Math.PI/14,u=w*Math.sin(a),z=h*Math.cos(a);
      if(d<.156){
        const theta=THREE.MathUtils.lerp(1.70,angle,smoothstep(-.085,.085,d));
        const bone=d<-.123?arm:elbow;
        const weight=bone===arm?smoothstep(-.256,-.154,d):smoothstep(-.146,.146,d);
        const index=xyz.length/3;
        vertex(bone,elbow.rest.x+side*(d*Math.sin(theta)-u*Math.cos(theta)),
          elbow.rest.y+d*Math.cos(theta)+u*Math.sin(theta),elbow.rest.z+d*(d<0?.202:.1495)+z,fur,weight);
        return index;
      }
      const q=j<=12?j:26-j;
      const edge=j===13||j===27;
      const x=edge?Math.sign(u)*.094:(q-6)*.0145;
      const arch=1-(x/.094)**2;
      const depth=edge?0:(j<13?1:-1)*(.019+.014*arch);
      const blend=smoothstep(.244,.299,d);
      const weight=smoothstep(.118,.249,d);
      return point(wrist,THREE.MathUtils.lerp(u,x,blend),d-.194+.008*arch*blend,
        THREE.MathUtils.lerp(z,depth,blend),weight);
    }));
    for(let i=1;i<loops.length;i++)join(loops[i-1],loops[i],i===13||i===14);
    const shoulder=xyz.length/3;
    vertex(arm,side*.226,.92,-.015,fur,0);
    close(loops[0].slice().reverse(),shoulder);

    const digit=(name,x,y,z)=>{
      const b=joint(name,[wrist.rest.x+side*(y*sn-x*cs),wrist.rest.y+y*cs+x*sn,wrist.rest.z+z],wrist);
      b.position.set(-side*x,y,z);
      fingers.push(b);
      return b;
    };
    const palm=loops.at(-1),web=[palm[27]];
    for(let i=1;i<4;i++)web.push(point(wrist,(i-2)*.0435,.113,0,1,.19));
    web.push(palm[13]);
    for(let i=0;i<4;i++){
      const lo=i*3,hi=26-lo,x=(i-1.5)*.0435;
      const length=[.060,.078,.084,.073][i],radius=[.0195,.022,.022,.021][i];
      const b=digit((waving?'wave-':'relaxed-')+'finger-'+i,x,.11,0);
      let prev=[...palm.slice(lo,lo+4),web[i+1],...palm.slice(hi-3,hi+1),web[i]];
      const pad=(t,r,j)=>{
        const a=(j-1.5)*Math.PI/5;
        return point(b,x*(1+.07*t)+r*Math.sin(a),.111+t*length,.009*t*t+r*Math.cos(a),
          smoothstep(0,.55,t),.11*(1-t)*Math.abs(Math.sin(a)));
      };
      for(const [t,r] of [[.14,1.1],[.34,1.04],[.61,.98],[.77,.91],[.89,.76],[.97,.45]]){
        const next=ring(10,j=>pad(t,r*radius,j));
        join(prev,next);
        prev=next;
      }
      close(prev,pad(1,0,0));
    }
    const thumb=digit(waving?'wave-thumb':'relaxed-thumb',.074,.061,.018);
    let prev=[...loops[12].slice(11,16),loops[13][15],...loops[14].slice(11,16).reverse(),loops[13][11]];
    for(const [x,y,z,r] of [[.087,.064,.023,.032],[.098,.072,.031,.028],
      [.108,.084,.038,.026],[.116,.097,.043,.024],[.122,.107,.045,.02],[.126,.113,.046,.013]]){
      const next=ring(12,j=>{
        const a=(j-2)*Math.PI/6,offset=Math.cos(a)*r;
        return point(thumb,x+.74*offset,y-.67*offset,z-r*Math.sin(a),smoothstep(.078,.113,x));
      });
      join(prev,next);
      prev=next;
    }
    close(prev,point(thumb,.129,.117,.046));
    // Relax the junctions once at construction. The mirrored arm reverses winding.
    const sum=new Float32Array(xyz.length-base*3),count=new Uint8Array(sum.length/3);
    for(let i=firstFace;i<triangles.length;i+=3){
      if(side>0)[triangles[i],triangles[i+1]]=[triangles[i+1],triangles[i]];
      for(let j=0;j<3;j++){
        const a=triangles[i+j]-base,b=triangles[i+(j+1)%3];
        count[a]++;
        for(let k=0;k<3;k++)sum[3*a+k]+=xyz[3*b+k];
      }
    }
    for(let i=0;i<count.length;i++)if(count[i]){
      for(let k=0;k<3;k++){
        const at=(base+i)*3+k;
        xyz[at]=THREE.MathUtils.lerp(xyz[at],sum[3*i+k]/count[i],.42);
      }
    }
    return wrist;
  }
  // Sweep through the knuckles and finish with a round pad. Falloff at
  // the roots gives the fingers a little separation even in snow light.
  function finger(b,points,radius){
    const start=xyz.length/3,n=10;
    const curve=new THREE.CatmullRomCurve3(points.map(p=>new THREE.Vector3(...p)));
    const steps=7,frames=curve.computeFrenetFrames(steps,false);
    const p=new THREE.Vector3(),tip=curve.getPoint(1);
    const endRadius=.77*radius;
    for(let i=0;i<=steps+3;i++){
      const k=Math.min(steps,i),t=k/steps,angle=(i-k)*Math.PI/6;
      const center=i<=steps?curve.getPoint(t):tip;
      const r=i<=steps?radius*(1.19-.42*t-.072*Math.sin(Math.PI*t*2)):endRadius*Math.cos(angle);
      for(let j=0;j<n;j++){
        const a=2*Math.PI*j/n;
        p.copy(center).addScaledVector(frames.tangents[k],endRadius*Math.sin(angle))
          .addScaledVector(frames.normals[k],r*Math.cos(a))
          .addScaledVector(frames.binormals[k],r*Math.sin(a));
        vertex(b,p.x,p.y,p.z,0xfffdf6);
        const shade=.115*(1-t);
        rgb[rgb.length-3]*=1-shade;
        rgb[rgb.length-2]*=1-.92*shade;
        rgb[rgb.length-1]*=1-.8*shade;
      }
    }
    stitch(start,steps+3,n);
  }
  // Set the eyes into the changing slope of the forehead. Successive
  // coloured rings share the same curved surface, including in profile.
  function eye(b,s,x,y,w,h,face,small){
    const n=26,base=xyz.length/3;
    const rim=small?0x311c19:0x363447;
    const layers=[[.001,.038,0xfffefa],[.49,.034,0xfffefa],[.80,.022,0xfffefa],
      [.845,.016,0xfffefa],[.86,.015,rim],[.976,.012,rim],[1,.002,rim],[1,-.024,rim]];
    for(const [r,d,color] of layers)for(let j=0;j<n;j++){
      const a=j*Math.PI*2/n,px=x+w*r*Math.sin(a),py=y+h*r*Math.cos(a);
      vertex(b,px,py,face(px,py)+d,color);
    }
    stitch(base,layers.length-1,n);
    const px=x-s*.006,py=y+(small?.013:-.009),z=face(px,py)+.034;
    // Shear the iris with the same local surface, avoiding protruding pupils.
    const iris=small?b:joint('iris'+s,[px,py,z],b);
    const first=xyz.length;
    oval(iris,small?0x241615:0x465c99,px,py,z,small?.043:.042,small?.049:.05,.012,16);
    if(!small){
      // Deep blue rim and a brighter lower iris, baked into the existing eye.
      for(let i=first;i<xyz.length;i+=3){
        const u=(xyz[i]-px)/.042,v=(xyz[i+1]-py)/.05;
        const edge=smoothstep(.66,1,u*u+v*v);
        const light=(1-.6*edge)*(1.22-.7*v);
        rgb[i]*=light;rgb[i+1]*=light*1.23;rgb[i+2]*=light*1.14;
      }
    }
    oval(iris,small?0x0c1521:0x26344f,px,py,z+.008,small?.035:.026,small?.042:.032,.009,14);
    oval(iris,0xffffff,px-.011,py+.017,z+.018,.011,.013,.004,10);
    if(!small)oval(iris,0xc3e7ff,px+.015,py-.01,z+.015,.004,.0048,.003,8);
    for(let j=first;j<xyz.length;j+=3)xyz[j+2]+=face(xyz[j],xyz[j+1])-face(px,py);
    return iris;
  }
  function foxMask(b,h,coat,cream){
    // Transverse sections from the nape through the cheekbones to the nose.
    const sections=[
      [-.064,.002,.001,.005],[-.045,.099,.009,.088],[.012,.158,.007,.142],
      [.078,.204,.004,.169],[.139,.221,.001,.177],[.197,.209,.002,.169],
      [.237,.182,.003,.148],[.266,.151,.001,.121],[.287,.127,-.007,.095],
      [.305,.104,-.018,.074],[.326,.088,-.03,.062],[.364,.076,-.044,.053],
      [.409,.06,-.054,.045],[.446,.043,-.055,.035],[.468,.023,-.053,.02],[.473,0,-.05,0]
    ];
    const sides=48,base=xyz.length/3;
    for(const [z,w,y,r] of sections){
      for(let j=0;j<sides;j++){
        const a=2*Math.PI*j/sides,v=Math.cos(a),flank=Math.abs(Math.sin(a));
        const cheek=Math.exp(-((z-.167)**2)/.013);
        const x=-w*Math.sin(a)*(1-.13*v*cheek);
        const py=y+v*r-.025*cheek*flank**4;
        const bib=py<-.027+.047*cheek-.021*smoothstep(.285,.42,z);
        const tint=bib?cream:py<.006&&z>.295?0xf78a37:coat;
        vertex(b,x,h+py,z,tint);
      }
    }
    stitch(base,sections.length-1,sides);
  }
  // The continuous dorsal contour doubles as the weight map for the spine.
  function hareBody(rig,head,tail){
    const {pelvis,spine,chest,neck}=rig;
    const profile=[
      // Height, half width, centre, depth, white bib.
      [.014,0,-.077,0,0],[.034,.095,-.082,.108,.13],[.083,.157,-.085,.169,.37],
      [.153,.182,-.082,.213,.56],[.218,.174,-.052,.216,.61],[.273,.156,-.009,.193,.65],
      [.315,.139,.029,.16,.63],[.344,.121,.052,.132,.72],[.361,.12,.075,.137,.86],
      [.386,.142,.093,.162,.91],[.417,.165,.108,.174,.75],[.452,.17,.114,.169,.54],
      [.493,.163,.114,.166,.35],[.539,.148,.104,.153,.04],[.58,.129,.091,.13,0],
      [.613,.09,.078,.099,0],[.634,.043,.074,.054,0],[.64,0,.074,0,0]
    ];
    const base=xyz.length/3,cols=40,rows=(profile.length-1)*3;
    // Only the coat changes volume. The load-bearing hip frame remains orthonormal.
    rig.flank=joint('flank',[0,.163,-.071],pelvis);
    rig.waist=joint('waist',[0,.216,-.042],spine);
    const axis=[rig.flank,rig.waist,chest,neck,head];
    const grey=new THREE.Color(0xd9e1eb),milk=new THREE.Color(0xfff9ed),color=new THREE.Color();
    const ring=[];
    for(let i=0;i<=rows;i++){
      const n=Math.min(profile.length-2,Math.floor(i/3)),t=i/3-n;
      const a=profile[Math.max(n-1,0)],b=profile[n],c=profile[n+1],d=profile[Math.min(n+2,profile.length-1)];
      for(let j=0;j<5;j++){
        ring[j]=b[j]+(c[j]-b[j])*t*t*(3-2*t)+.5*t*(1-t)*((1-t)*(c[j]-a[j])-t*(d[j]-b[j]));
      }
      const [y,w,z,r,bib]=ring;
      const link=y<.192?0:y<.274?1:y<.337?2:3;
      const mix=link===0?smoothstep(.116,.192,y):link===1?smoothstep(.192,.274,y):
        link===2?smoothstep(.274,.337,y):smoothstep(.337,.411,y);
      const cheek=Math.exp(-(((y-.42)/.043)**2));
      for(let k=0;k<cols;k++){
        const angle=k*2*Math.PI/cols,s=Math.sin(angle),f=Math.cos(angle);
        const mask=smoothstep(1-bib,1.22-bib,f+.022*Math.sin(8*angle+147*y));
        color.copy(grey).lerp(milk,mask).multiplyScalar(1-.12*cheek*Math.max(0,-f)-.09*(1-smoothstep(.04,.18,y)));
        const x=w*s*(1+.074*cheek*Math.max(0,f));
        vertex(axis[link+1],x,y,z+r*f+.013*cheek*Math.max(f,0)**3,color.getHex(),mix,axis[link]);
      }
    }
    stitch(base,rows,cols);
    loft(tail,0xfffcf4,[[.104,0,-.249,0],[.126,.043,-.27,.048],[.171,.073,-.282,.075],
      [.217,.059,-.29,.061],[.243,.032,-.3,.037],[.256,0,-.308,0]],22);
  }

  function hareEar(ear,side){
    const tip=joint('ear-tip'+side,[side*.109,.745,.09],ear);
    const base=xyz.length/3,cols=32,rows=26;
    const color=new THREE.Color(),shell=new THREE.Color(0xe4e9f1),rose=new THREE.Color(0xe9a29e);
    for(let j=0;j<=rows;j++){
      const u=j/rows,shape=Math.sin(Math.PI*u)**.52;
      const w=(.047+.017*u)*shape,d=(.041-.018*u)*shape;
      for(let k=0;k<cols;k++){
        const a=k*2*Math.PI/cols,s=Math.sin(a),f=Math.cos(a);
        const inner=smoothstep(.61,.87,f)*gesture(u,.105,.23,.8,.944);
        const x=side*(.067+.084*u-.011*u*u)+w*s;
        const z=.101+.022*Math.sin(4.5*u)-.053*u*u+d*f-.023*inner;
        color.copy(shell).lerp(rose,inner).multiplyScalar(1-.18*inner*shape-.15*smoothstep(.82,.99,u));
        vertex(tip,x,.561+.369*u,z,color.getHex(),smoothstep(.29,.72,u),ear);
      }
    }
    stitch(base,rows,cols);
    return tip;
  }

  // A single tapered sole with four soft toe ridges, weighted through the ball of the foot.
  function hindFoot(paw,side,length,w){
    const {x,y,z}=paw.rest;
    const toes=joint('hind-toes'+side,[x,y,z+.69*length],paw);
    const base=xyz.length/3,cols=36,rows=23;
    for(let j=0;j<=rows;j++){
      const u=j/rows,shape=Math.sin(Math.PI*u)**.53;
      for(let k=0;k<cols;k++){
        const angle=k*2*Math.PI/cols,s=-Math.sin(angle),f=Math.cos(angle);
        const spread=s*shape;
        const groove=(.5+.5*Math.cos(4*Math.PI*spread))**4*gesture(u,.59,.79,.92,1)
          *smoothstep(.05,.58,f)*(1-smoothstep(.63,.82,Math.abs(spread)));
        const xx=x+w*shape*(.92+.19*u)*s;
        const yy=y+shape*(f>0?.052*f*(1-.28*u)-.009*groove:-.041*(-f)**.63);
        const zz=z+length*(2.08*u-.67-.022*groove);
        const tint=groove>.48?0xebe4de:f<-.67?0xe2dbdc:0xfff9ef;
        vertex(toes,xx,yy,zz,tint,smoothstep(.53,.86,u),paw);
      }
    }
    stitch(base,rows,cols);
    return toes;
  }

  // Bind in a straight pose. Neighbouring joints share the skin at each flexion.
  function woodlandLeg(fox,rear,side,coat,rig){
    const tag=(rear?'hind':'fore')+side;
    const x=side*(rear?.138:.098),y=rear?.235:fox?.425:.316,z=rear?-.113:.086;
    const thigh=rear?(fox?.223:.188):(fox?.186:.149);
    const shin=rear?(fox?.228:.192):(fox?.202:.159);
    const heel=rear?(fox?.133:.113):.078;
    const owner=fox?root:rear?rig.pelvis:rig.chest;
    const top=joint(tag,[x,y,z],owner);
    const bend=joint((rear?'knee':'elbow')+tag,[x,y-thigh,z],top);
    const ankle=joint((rear?'hock':'wrist')+tag,[x,y-thigh-shin,z],bend);
    const sole=y-thigh-shin-heel;
    const paw=joint('paw'+tag,[x,sole,z],ankle);
    const width=rear?(fox?.095:.103):.061;
    const sock=fox?0x603126:0xe9edf2,palm=fox?0x39232a:0xf8f2e7;
    const fore=!fox&&!rear;
    const toes=fore?joint('fore-toes'+side,[x,sole-.049,z],paw):null;
    const base=xyz.length/3,sides=fox?16:fore?32:24;
    const rings=fox?[[-.42,0],[-.34,.62],[-.14,.91],[.07,1],[.31,1.02],[.57,.96],[.78,.78],[.91,.68],
      [1,.63],[1.13,.65],[1.26,.66],[1.48,.57],[1.76,.46],[1.89,.43],[2,.45],
      [2.16,.41],[2.51,.39],[2.85,.41],[3,.44],[3.14,.29],[3.21,0]]:
      [[-.53,0],[-.49,.34],[-.42,.56],[-.29,.79],[-.14,.916],[.015,.989],[.16,1.02],
       [.29,1.025],[.43,1.01],[.56,.95],[.68,.862],[.79,.774],[.91,.73],[1,.712],
       [1.1,.705],[1.23,.66],[1.4,.609],[1.62,.525],[1.82,.474],[1.94,.459],[2,.45],
       [2.13,.418],[2.31,.397]];
    // Front toes continue the same skin along the bind axis, without a separate heel.
    if(fore)rings.push([2.5,.4],[2.7,.415],[2.84,.44],[3,.49],[3.16,.54],[3.32,.573],
      [3.5,.61],[3.66,.625],[3.8,.625],[3.93,.607],[4.05,.55],[4.15,.42],[4.22,.28],[4.27,0]);
    else if(!fox)rings.push([2.55,.37],[2.81,.351],[3,.32],[3.09,.21],[3.15,0]);
    const haunch=rear&&!fox?joint('haunch'+side,[x,y,z],top):top;
    const joints=[haunch,bend,ankle,paw];
    // Hold the section through deeply folded knees and hocks.
    const rolls=fox?null:[
      joint('fold-'+bend.name,[x,y-thigh,z],top),
      joint('fold-'+ankle.name,[x,y-thigh-shin,z],bend)
    ];
    for(let i=rings.length-1;i>=0;i--){
      const [u,r]=rings[i];
      const d=u<1?u*thigh:u<2?thigh+(u-1)*shin:thigh+shin+(u-2)*heel;
      const j=clamp(Math.round(u),1,3);
      const mix=fore&&j===3?smoothstep(2.56,3.44,u):smoothstep(j-.23,j+.23,u);
      const tint=u<1.38?coat:u<1.9?(fox?0xa64c26:coat):u<2.76?sock:palm;
      const radius=width*r*(rear?1:1+.28*smoothstep(.71,1.83,u));
      for(let k=0;k<sides;k++){
        const angle=k*2*Math.PI/sides;
        const depth=radius*(rear?1.39-.3*smoothstep(.48,1.54,u):fore?1.13-.33*smoothstep(2.65,3.53,u):1.13);
        const lateral=Math.sin(angle),front=Math.cos(angle);
        const outer=side*lateral;
        const vx=x+lateral*radius*(fox?1:rear?1.02:.93);
        const vz=z+front*depth*(fox?1:rear?1.07-.14*smoothstep(.35,1.3,u):1);
        if(fore&&u>=3.5){
          const groove=(.5+.5*Math.cos(4*Math.PI*lateral))**4*gesture(u,3.5,3.91,4.14,4.27)
            *smoothstep(.15,.55,front)*(1-smoothstep(.63,.82,Math.abs(lateral)));
          const profile=front<0?-((-front)**.71):front;
          vertex(toes,vx,y-d,z+profile*depth-.005*groove,groove>.48?0xebe4de:palm,
            smoothstep(3.5,3.85,u),paw);
        }else if(!fox&&u<.57){
          // Blend the upper limb into the moving pelvis or rib cage.
          const pull=.032*(1-smoothstep(-.48,.32,u));
          const influence=smoothstep(-.56,.31,u+.19*outer);
          vertex(haunch,vx-pull*side,y-d,vz,tint,influence,owner);
        }else if(!fox&&j<=2){
          const bone=u<j?joints[j-1]:joints[j];
          const span=j===1?.37:.27;
          vertex(rolls[j-1],vx,y-d,vz,tint,1-smoothstep(0,span,Math.abs(u-j)),bone);
        }else vertex(joints[j],vx,y-d,vz,tint,mix,joints[j-1]);
      }
    }
    stitch(base,rings.length-1,sides);
    // Only the hind feet and fox paws need a separate sole.
    const length=rear&&!fox?.118:rear?.092:.074,w=rear?(fox?.062:.054):fox?.052:.048;
    const leg={top,bend,ankle,paw,thigh,shin,heel,rear,side,x,y,z,length,planted:false};
    if(!fox){
      leg.toes=toes??hindFoot(paw,side,length,w);
      leg.rolls=rolls;
      if(rear)leg.haunch=haunch;
      leg.anchor=new THREE.Vector3();
      leg.counter=new THREE.Quaternion();
      return leg;
    }
    oval(paw,palm,x,sole,z+length*.28,w,.042,length,16);
    oval(paw,fox?0x34212a:0xc2babb,x,sole-.029,z+length*.21,w*.61,.014,length*.51,10);
    for(let k=-1;k<=1;k++){
      const tx=x+k*w*.55,tz=z+length*(1.03-.09*Math.abs(k));
      oval(paw,fox?0x42282a:0xfff9ef,tx,sole-.009,tz,w*.435,.032,length*.41,11);
      oval(paw,fox?0x211c23:0xd9c4bd,tx,sole-.032,tz,w*.29,.011,length*.25,8);
    }
    return leg;
  }
  function foxBrush(baseBone,coat,cream){
    const links=[baseBone],pivot=baseBone.rest;
    for(let i=1;i<4;i++)links.push(joint('brush'+i,[pivot.x,pivot.y,pivot.z-.29*i],links[i-1]));
    const begin=xyz.length/3;
    for(let j=0;j<=32;j++){
      const t=j/32,u=t*4,i=clamp(Math.round(u),1,3);
      const radius=.145*Math.pow(Math.sin(Math.PI*t),.59)*(.77+.3*Math.sin(t*4.05));
      for(let k=0;k<16;k++){
        const a=k*Math.PI/8,r=radius*(1+.033*Math.sin(5*a+8*t));
        vertex(links[i],pivot.x+r*Math.cos(a),pivot.y-r*Math.sin(a),pivot.z-u*.29,
          t>.68+.042*Math.cos(5*a)?cream:coat,smoothstep(i-.46,i+.46,u),links[i-1]);
      }
    }
    stitch(begin,32,16);
    return links;
  }
  function finish(sculpt){
    const g=new THREE.BufferGeometry();
    g.setAttribute('position',new THREE.Float32BufferAttribute(xyz,3));
    g.setAttribute('color',new THREE.Float32BufferAttribute(rgb,3));
    g.setAttribute('skinIndex',new THREE.Uint16BufferAttribute(joints,4));
    g.setAttribute('skinWeight',new THREE.Float32BufferAttribute(weights,4));
    g.setIndex(triangles);
    if(sculpt)sculpt(g.attributes);
    g.computeVertexNormals();g.computeBoundingSphere();
    const mesh=new THREE.SkinnedMesh(g,material);
    mesh.name=name;mesh.castShadow=mesh.receiveShadow=true;
    mesh.add(root);mesh.bind(new THREE.Skeleton(bones));
    mesh.boundingSphere=g.boundingSphere.clone();
    mesh.boundingSphere.radius+=.42;
    return mesh;
  }
  return {root,oval,path,loft,joint,finish,foxMask,eye,forepaw,cupPaw,woodlandLeg,foxBrush,hareBody,hareEar};
}

function makeWoodlandGuest(material,fox){
  const {root,oval,loft,path,joint,finish,foxMask,woodlandLeg,foxBrush,hareBody,hareEar}=
    courtyardSkin(fox?'winter-fox':'mountain-hare',material);
  const coat=fox?0xe86a28:0xd9e1eb,cream=0xfff1d8,ink=0x291e27;
  const h=fox?.70:.47;
  const body=joint('spine',[0,fox?.31:.21,0],root);
  let rig=null;
  if(!fox){
    const pelvis=joint('pelvis',[0,.189,-.092],body);
    const chest=joint('rib-cage',[0,.276,.041],body);
    const neck=joint('neck',[0,.348,.084],chest);
    rig={pelvis,spine:body,chest,neck,tips:[]};
  }
  const head=joint('head',[0,h-.065,.11],rig?.neck??body);
  const tail=joint('tail',fox?[.06,.14,-.18]:[0,.154,-.245],rig?.pelvis??root);
  const ears=[],eyes=[],legs=[],brush=fox?foxBrush(tail,coat,cream):null;
  if(fox){
    loft(body,coat,[[0,.09,-.06,.106],[.08,.205,-.061,.191],[.26,.179,-.05,.182],
      [.48,.158,.046,.16],[.60,.14,.088,.14],[.68,0,.1,0]],20);
    loft(body,cream,[[.20,0,.16,0],[.40,.112,.166,.064],[.51,.151,.16,.099],[.58,.147,.175,.094],[.65,.098,.125,.061],[.69,0,.11,0]],24);
    foxMask(head,h,coat,cream);
  }else{
    hareBody(rig,head,tail);
  }
  for(const s of [-1,1]){
    legs.push(woodlandLeg(fox,false,s,coat,rig),woodlandLeg(fox,true,s,coat,rig));
    const ear=joint('ear',[s*.096,h+.077,.096],head);
    ears.push(ear);
    if(fox){
      loft(ear,(y,f)=>y>h+.257?ink:f>.67&&y>h+.112?0x75372c:coat,[[h+.05,.092,.108,.069,s*.11],
        [h+.144,.093,.092,.057,s*.127],[h+.224,.059,.073,.042,s*.153],
        [h+.293,.023,.058,.022,s*.171],[h+.315,0,.056,0,s*.18]],20);
    }else rig.tips.push(hareEar(ear,s));
    const x=(fox?.09:.083)*s,z=fox?.293:.254,y=h+(fox?.036:.02);
    const eye=joint('eye',[x,y,z],head);
    const pupil=joint('pupil',[x,y,z+.024],eye);
    const brow=joint('brow',[x,y+.058,z-.017],head);
    eyes.push({eye,pupil,brow});
    // Each lid closes around a separate glossy iris.
    oval(eye,fox?0x642915:0x786877,x,y,z,.044,.055,.022,18);
    oval(eye,fox?0xe4c6a2:0xffeee0,x,y-.002,z+.003,.041,.05,.022,18);
    oval(pupil,ink,x,y,z+.011,.036,.045,.02,20);
    oval(pupil,fox?0xd07926:0x5489a4,x,y-.004,z+.017,.032,.04,.018,20);
    oval(pupil,0x15111f,x,y+.002,z+.024,.026,.034,.017,18);
    oval(pupil,0xffffff,x-.011,y+.017,z+.04,.009,.011,.004,10);
    oval(pupil,0xd3efff,x+.014,y-.014,z+.038,.0045,.0045,.003,8);
    path(brow,fox?0x7d361c:0x766574,[[x-.026*s,y+.063,z+.005],[x,y+.069,z+.004],
      [x+.029*s,y+.052,z+.007]],[.003,.007,.001],7,8);
    if(!fox){
      const depth=.257,d=.059;
      oval(head,cream,s*.042,h-.059,depth,.072,.062,d,22);
      const lip=depth+d;
      path(head,0x562b28,[[0,h-.065,lip-.012],[s*.017,h-.084,lip-.009],
        [s*.04,h-.088,lip-.008],[s*.062,h-.08,lip-.007]],[.003,.0038,.003,.001],6,10);
      for(let i=0;i<3;i++){
        const v=i-1;
        oval(head,0xb78364,s*(.064+.008*(i%2)),h-.047+v*.011,lip-.006,.003,.003,.002,7);
        path(head,0xc2afad,[[s*.069,h-.056+v*.01,lip-.012],
          [s*.136,h-.054+v*.018,lip-.003],[s*(.209-i*.011),h-.059+v*.038,lip-.009]],
          [.0013,.001,.0001],5,6);
      }
      continue;
    }
    // Dark corners of the mouth run back along the sides of the jaw.
    path(head,0x55201d,[[s*.026,h-.077,.449],[s*.049,h-.079,.415],
      [s*.071,h-.066,.36],[s*.086,h-.045,.325],[s*.097,h-.033,.313]],
      [.001,.0035,.0036,.003,.0001],7,18);
    for(let i=0;i<3;i++){
      oval(head,0x9e633c,s*(.064-.006*i),h-.05+i*.007,.395+i*.012,.003,.003,.003,6);
    }
    for(let j=0;j<3;j++){
      const a=.261-.018*j;
      path(head,cream,[[s*.151,h-.033-j*.02,.165],[s*(a-.06),h-.038-j*.024,.144],
        [s*a,h+.009-j*.042,.074]],[.05,.036,0],14,9);
      path(body,cream,[[s*.054,.49-j*.052,.207],[s*.088,.428-j*.05,.18],
        [s*(.131-j*.026),.398-j*.07,.168]],[.045,.036,0],12,7);
    }
  }
  const tip=fox?.464:.316;
  const nose=joint('nose',[0,h-.042,tip],head);
  if(fox){
    loft(nose,0x211920,[[h-.074,0,tip,0],[h-.057,.033,tip,.021],[h-.041,.04,tip,.024],
      [h-.026,.03,tip,.019],[h-.023,.006,tip,0]],24);
    oval(nose,0x9b8583,-.011,h-.034,tip+.02,.011,.003,.002,10);
  }else{
    loft(nose,0xc66a76,[[h-.066,0,tip,0],[h-.049,.021,tip,.014],[h-.036,.03,tip,.018],
      [h-.024,.019,tip,.011],[h-.023,0,tip,0]],20);
    oval(nose,0xffbbb3,-.008,h-.032,tip+.016,.008,.003,.002,9);
    path(head,0x522124,[[0,h-.05,tip-.008],[0,h-.067,tip-.011]],[.003,.0025],6);
  }
  const mesh=finish(({position,color,skinIndex})=>{
    for(let i=0;i<position.count;i++){
      const bone=skinIndex.getX(i);
      if(bone!==body.slot&&bone!==head.slot&&bone!==tail.slot)continue;
      const y=position.getY(i),z=position.getZ(i);
      const underChin=bone===body.slot?.31*Math.exp(-((y-h+.16)**2)/.006):0;
      const shade=1-underChin-.28*(1-smoothstep(0,.14,y))-.13*smoothstep(.04,.31,-z);
      color.setXYZ(i,color.getX(i)*shade,color.getY(i)*shade,color.getZ(i)*(.22+.78*shade));
    }
  });
  mesh.renderOrder=-3;
  mesh.boundingSphere.radius+=.77;
  return {mesh,body,head,tail,ears,eyes,nose,fox,legs,brush,rig};
}

function animateWoodlandGuest(animal,time,watching){
  const {head,ears,eyes,tail,fox}=animal;
  const t=time+(fox?0:3.74),cycle=t%12;
  const listen=gesture(cycle,1,2.1,4,5.3),sniff=gesture(cycle,6,6.8,8.5,9.3);
  const twitch=gesture(t%5,0,.12,.24,.63);
  const blink=gesture(t%4.7,1,1.065,1.12,1.22);
  head.rotation.y=(fox?1:-1)*((fox?.64:.46)*listen+.08*Math.sin(t*.92));
  head.rotation.x=-.07-.43*watching+sniff*(.27+.055*Math.sin(t*9))+.025*Math.sin(t*2.7);
  head.rotation.z=(fox?.16:-.12)*listen;
  ears[0].rotation.z=.21*twitch+.065*listen;
  ears[1].rotation.x=-.24*listen-.41*twitch;
  ears[1].rotation.z=fox?-.04:-.16+.07*Math.sin(t*2);
  if(!fox)tail.rotation.z=.14*sniff;
  animal.nose.position.y=animal.nose.rest.y-head.rest.y+.0035*Math.sin(t*13)*(sniff+.34);
  const glance=gesture(t%6.3,.16,.28,1.37,1.64);
  for(let i=0;i<2;i++){
    const {eye,pupil,brow}=eyes[i];
    const side=i?1:-1;
    eye.rotation.set(fox?-.46:-.12,side*(fox?.44:.51),fox?side*.21:0,'YXZ');
    brow.rotation.set(fox?-.51:-.12,eye.rotation.y,0,'YXZ');
    eye.scale.set(fox?1.02:1,(fox?.71:1)*(1-.94*blink),.79);
    pupil.position.x=(.001+.005*glance)*(fox?-1:1)-side*(fox?.008:.006);
    pupil.position.z=.021;
    pupil.scale.z=.69;
    pupil.position.y=.005*watching-.003*sniff-(fox?.009:.002);
    brow.position.z=brow.rest.z-head.rest.z-(fox?.029:0);
    brow.position.y=brow.rest.y-head.rest.y-(fox?.012:0)+.009*listen*(i?1:.4)+.007*watching-.005*blink;
  }
}

// Timed cubic tracks have a shared velocity at each knot, including the exact crossing.
function trail(keys){
  return keys.map(([t,x,z],i)=>{
    const a=keys[i-1],b=keys[i+1];
    const speed=a&&b?1/(b[0]-a[0]):0;
    return {t,x,z,dx:speed?(b[1]-a[1])*speed:0,dz:speed?(b[2]-a[2])*speed:0};
  });
}
function sampleTrail(keys,t,p){
  let i=1;
  while(i<keys.length-1&&t>keys[i].t)i++;
  const a=keys[i-1],b=keys[i],span=b.t-a.t,u=clamp((t-a.t)/span,0,1);
  const k=u*u*(3-2*u),l=u*(1-u)*(1-u)*span,r=u*u*(u-1)*span;
  const dx=b.x-a.x,dz=b.z-a.z;
  p.set(a.x+k*dx+l*a.dx+r*b.dx,0,a.z+k*dz+l*a.dz+r*b.dz);
  const v=clamp(u,.001,.999),dk=6*v*(1-v)/span,dl=(1-v)*(1-3*v),dr=v*(3*v-2);
  return Math.atan2(dk*dx+dl*a.dx+dr*b.dx,dk*dz+dl*a.dz+dr*b.dz);
}
function turnTo(a,b,u){
  return a+Math.atan2(Math.sin(b-a),Math.cos(b-a))*u;
}

function chaseTracks(x,small){
  const z=routeZ(x),left=small?-3.36:-5.05,right=small?3.29:3.74;
  const hare=small?[-2.59,.77]:[-7.01,-.29],fox=small?[2.54,.87]:[6.94,-.66];
  const corner=small?2.45:3.07;
  const back=[[1.97,right,2.13],[2.94,corner,-.61],[4.19,.95,-3.39],[5.19,-1.85,-3.03]];
  return [
    trail([[-7.6,...fox],[-6.43,small?3.35:4.2,small?-.89:.81],[-5.28,2.75,-2.62],
      [-4.25,-.28,-3.62],[-3.14,-2.95,-2.43],[-2.02,small?-3.15:-3.67,.66],
      [-.82,small?-2.69:-4.87,3.21],[.35,x-1.42,z+1.04],[.99,x+.45,z+.98],
      [1.71,(right+x)*.5+.54,3.58],...back.slice(0,3).map(([t,a,b])=>[t+.82,a,b]),
      [5.95,-.66,-3.94],[6.68,.74,-4.43],[7.54,2.96,-3.13],
      [8.52,small?3.42:4.24,small?-.94:.35],[9.83,...fox]]),
    trail([[-2.55,...hare],[-1.54,left,2.17],[-.65,x-1.75,z-.34],[0,x,z+.18],
      [.62,x+1.98,z+.42],[1.29,(right+x)*.5+1.52,3.54],...back,
      [6.26,small?-3.34:-3.61,-.57],[7.36,left,.96],[8.6,...hare]])
  ];
}

// Two braided leads share one indexed tube mesh. The loop follows the fingers.
function makeReins(){
  const geo=new THREE.BufferGeometry(),indices=[];
  const pos=new THREE.BufferAttribute(new Float32Array(2*13*6*3),3);
  geo.setAttribute('position',pos.setUsage(THREE.DynamicDrawUsage));
  for(let n=0;n<2;n++)for(let j=0;j<12;j++)for(let i=0;i<6;i++){
    const a=(n*13+j)*6,b=a+i,c=a+(i+1)%6;
    indices.push(b,c,b+6,c,c+6,b+6);
  }
  geo.setIndex(indices);
  const rope=new THREE.Mesh(geo,new THREE.MeshStandardMaterial({color:0xe6a348,roughness:.74,side:THREE.DoubleSide}));
  rope.frustumCulled=false;
  rope.name='sled-reins';
  return rope;
}
function bendReins(rope,p,tension,sway=0){
  const geo=rope.geometry,pos=geo.attributes.position;
  let index=0;
  // Each line hangs independently between the rail and the moving hand.
  for(let n=0;n<2;n++){
    const z0=n?.23:-.23,dx=p.x+.61,dy=p.y-.438,dz=p.z-z0;
    const span=Math.max(.001,Math.hypot(dx,dz)),length=Math.hypot(span,dy);
    const sag=Math.min(.025+.245*(1-tension)+.064*(1-smoothstep(.72,1,length)),
      .25*(Math.sqrt(.368)+Math.sqrt(Math.max(0,p.y-.07)))**2);
    const nx=-dz/span,nz=dx/span;
    for(let i=0;i<=12;i++){
      const u=i/12,bow=4*u*(1-u),offset=sway*bow;
      const x=-.61+u*dx+nx*offset,y=.438+u*dy-bow*sag,z=z0+dz*u+nz*offset;
      const slope=dy-(4-8*u)*sag,inverse=1/Math.hypot(span,slope);
      for(let k=0;k<6;k++){
        const r=.015*Math.cos(k*Math.PI/3)*inverse,l=.015*Math.sin(k*Math.PI/3);
        pos.setXYZ(index++,x-r*slope*dx/span+l*nx,y+r*span,z-r*slope*dz/span+l*nz);
      }
    }
  }
  pos.needsUpdate=true;
  geo.computeVertexNormals();
}

function makeMoomin(material,seated) {
  const {root,oval,path,loft,joint,finish,eye,forepaw,cupPaw}=courtyardSkin(seated?'moomin-on-bench':'moomin-by-snowman',material);
  const coat=0xfffdf6,ink=0x433848,pale=0xce8e95;
  const body=joint('belly',[0,.32,0],root);
  const head=joint('head',[0,1.09,.015],body);
  const gaze=joint('eyes',[0,1.401,.29],head);
  const tail=joint('tail',[0,.53,-.33],body);
  const ears=[],arms=[],feet=[],irises=[],brows=[],fingers=[];
  const eyelids=joint('closed-lids',[0,1.401,.29],head);
  let wrist,freePaw,tea;
  const faceRings=[
    [1.325,.29,.013,.334],[1.369,.281,.003,.319],[1.413,.272,-.004,.308],
    [1.472,.263,-.012,.296],[1.551,.244,-.019,.265],[1.619,.208,-.022,.218],
    [1.672,.143,-.025,.16],[1.701,.078,-.027,.083],[1.712,0,-.028,0]
  ];
  // One surface from belly to crown. The last two columns trace the chin and
  // nose independently of the rear arc so the muzzle never protrudes at the nape.
  const profile=[
    [.195,0,-.04,0],[.211,.15,-.04,.134],[.253,.258,-.038,.237],
    [.337,.365,-.032,.329],[.456,.412,-.018,.396],[.59,.423,-.008,.408],
    [.739,.403,-.019,.382],[.815,.388,-.026,.365],
    [.868,.375,-.03,.353,.854,.308],[.913,.365,-.032,.346,.871,.309],
    [.955,.356,-.032,.341,.868,.345],[1.005,.344,-.03,.337,.878,.471],
    [1.061,.334,-.027,.332,.91,.557],[1.12,.324,-.022,.328,.971,.621],
    [1.176,.315,-.016,.326,1.052,.657],[1.224,.307,-.009,.326,1.13,.648],
    [1.262,.301,-.002,.331,1.205,.604],[1.29,.296,.005,.33,1.246,.52],
    [1.308,.293,.01,.333,1.285,.42],...faceRings
  ].map(([y,w,z,d,fy=y,fz=z+d])=>[y,w,z,d,0,fy-y,fz-z-d]);
  loft(head,coat,profile,40,null,(emit,[y,,z,d,,dy,dz],x,front)=>{
    const f=Math.max(0,front)**2;
    const h=y+dy*f,depth=z+front*d+dz*f;
    if(y<.739)emit(body,x,h,depth,coat,smoothstep(.30,.739,y));
    else{
      const neck=smoothstep(.739,1.55,y);
      const jaw=smoothstep(.739,.955,y);
      emit(head,x,h,depth,coat,THREE.MathUtils.lerp(neck,jaw,smoothstep(-.1,.8,front)));
    }
  });
  const face=(x,y)=>{
    let i=1;while(i<faceRings.length-1&&faceRings[i][0]<y)i++;
    const a=faceRings[i-1],b=faceRings[i],u=(y-a[0])/(b[0]-a[0]);
    const w=a[1]+(b[1]-a[1])*u,d=a[3]+(b[3]-a[3])*u;
    return a[2]+(b[2]-a[2])*u+d*Math.sqrt(Math.max(0,1-(x/w)**2));
  };
  // The cup pivot and both palms move as a single grip.
  const cup=seated?joint('cup',[0,.722,.531],body):null;
  if(seated){
    // Slender tapered cup with a rolled rim and a snowflake below the grip.
    const vanilla=0xffefc3,glaze=new THREE.Color(0xfad18d),tint=new THREE.Color();
    const ceramic=(y,front,j)=>{
      const offset=.02*Math.sign(Math.sin(j*Math.PI/16));
      const cover=1-smoothstep(.067,.099,Math.abs(y-.716+offset));
      const shadow=cover*(1-.56*smoothstep(.96,1,front));
      return tint.copy(glaze).multiplyScalar(1-.38*shadow).getHex();
    };
    const ring=y=>[y,cupRadius(y),.531,cupRadius(y)];
    loft(cup,ceramic,[[.545,0,.531,0],[.548,.072,.531,.072],[.553,.081,.531,.081],
      ...[.562,.604,.636,.66,.71,.77,.79,.818,.857,.865].map(ring)],32);
    for(const y of [.563,.847]){
      const r=cupRadius(y)+.001;
      loft(cup,vanilla,[[y-.003,r,.531,r],[y+.003,r+.0005,.531,r+.0005]],32);
    }
    loft(cup,0xffdf9c,[[.857,.104,.531,.104],[.866,.108,.531,.108],
      [.875,.106,.531,.106],[.878,.098,.531,.098],[.868,.095,.531,.095]],32);
    const enamel=(x,y)=>[x,.605+y,.531+Math.sqrt(cupRadius(.605+y)**2-x*x)];
    for(let i=0;i<6;i++){
      const a=i*Math.PI/3,dx=Math.sin(a),dy=Math.cos(a);
      path(cup,vanilla,[enamel(0,0),enamel(.031*dx,.031*dy)],[.0035,.002],6,3);
      for(const side of [-1,1]){
        path(cup,vanilla,[enamel(.016*dx,.016*dy),
          enamel(.024*dx+.008*dy*side,.024*dy-.008*dx*side)],[.0025,.0015],5,2);
      }
    }
    loft(cup,0xbd8143,[[.869,.095,.531,.095],[.818,.092,.531,.092],[.687,.084,.531,.084],[.604,0,.531,0]],18);
    tea=joint('tea',[0,.823,.531],cup);
    oval(tea,0x763819,0,.823,.531,.094,.005,.094,24);
  }
  for(const s of [-1,1]){
    const ear=joint('ear'+s,[s*.152,1.56,-.031],head);
    ears.push(ear);
    loft(ear,coat,[
      [1.564,.063,-.027,.067,s*.144],[1.64,.075,-.032,.073,s*.147],
      [1.718,.056,-.049,.058,s*.162],[1.803,.031,-.057,.032,s*.182],
      [1.838,.013,-.062,.012,s*.191],[1.845,0,-.064,0,s*.193]
    ],18);
    loft(ear,y=>y<1.67?0xe7bcb1:y<1.74?pale:0xba7886,[
      [1.646,0,.034,0,s*.145],[1.664,.035,.035,.009,s*.148],
      [1.727,.026,.007,.01,s*.164],[1.805,0,-.022,0,s*.185]
    ],14);
    path(ear,0x805d68,[[s*.122,1.656,.037],[s*.146,1.728,.012],[s*.185,1.805,-.022]],[.003,.005,.001],6);
    irises.push(eye(gaze,s,s*.117,1.401,.069,.079,face,false));
    const lid=[[.056,1.397],[.086,1.384],[.116,1.38],[.151,1.386],[.18,1.404]];
    path(eyelids,ink,lid.map(([x,y])=>[s*x,y,face(x,y)+.008]),[.002,.006,.007,.006,.002],6);
    {
      const eyebrow=joint('brow'+s,[s*.113,1.54,.222],head);
      brows.push(eyebrow);
      const y=1.536;
      const brow=[[.06,y+.015],[.088,y+.021],[.131,y+.012],[.167,y-.02]];
      path(eyebrow,ink,brow.map(([x,y])=>[s*x,y,face(x,y)+.006]),[.003,.007,.007,.002],7);
    }
    const arm=joint('arm'+s,[s*.29,.921,-.01],body);
    arms.push(arm);
    if(seated)cupPaw(arm,cup,s);
    else if(s<0)wrist=forepaw(arm,s,fingers);
    else freePaw=forepaw(arm,s,fingers);
    const foot=joint('foot'+s,[s*.18,.371,0],root);
    feet.push(foot);
    if(seated){
      // Curved knee, ankle and toes share one continuous surface.
      loft(foot,coat,[
        [.027,0,.559,0,s*.235],[.039,.067,.561,.113,s*.235],
        [.069,.104,.545,.169,s*.235],[.107,.114,.532,.174,s*.235],
        [.145,.112,.501,.141,s*.235],[.188,.114,.473,.116,s*.235],
        [.257,.129,.441,.143,s*.234],[.327,.147,.38,.211,s*.226],
        [.391,.153,.337,.236,s*.218],[.455,.134,.322,.218,s*.207],
        [.515,.093,.316,.149,s*.202],[.54,0,.295,0,s*.2]
      ],34);
    }else{
      loft(foot,coat,[
        [-.023,0,.11,0,s*.21],[-.016,.076,.112,.163,s*.21],
        [.008,.109,.095,.202,s*.206],[.049,.12,.089,.212,s*.201],
        [.082,.121,.074,.183,s*.198],[.115,.113,.033,.13,s*.193],
        [.178,.117,.015,.114,s*.19],[.277,.136,.009,.132,s*.179],
        [.353,.129,.001,.122,s*.176],[.42,0,-.005,0,s*.17]
      ],34,y=>1-smoothstep(.15,.43,y));
    }
  }
  const sign=seated?1:-1;
  const tip=[sign*.92,seated?.908:.662,seated?.29:-.55];
  path(tail,coat,seated?[[0,.53,-.29],[.41,.426,-.174],[.7,.54,.244],[.796,.801,.31],tip]:
      [[0,.53,-.324],[-.295,.486,-.414],[-.588,.407,-.43],[-.811,.547,-.49],tip],[.027,.024,.021,.019,.016],10,22);
  // Offset the seven locks in depth so the brush reads from the side.
  for(let j=-3;j<=3;j++){
    const swept=.014*j+Math.cos(j*1.29)*.011;
    path(tail,coat,[tip,[sign*.969,tip[1]+.065,tip[2]+j*.009],
      [sign*(1.019+.019*j),tip[1]+.133-swept,tip[2]+j*.015],
      [sign*(1.065+j*.039),tip[1]+.211-.014*Math.abs(j)-swept,tip[2]+.043*Math.sin(j*.71)]],
      [.017,.023,.018,.0035],7,10);
  }
  // Shape the toes before generating normals so the entire leg stays smooth.
  const mesh=finish(({position,color,skinIndex})=>{
    for(let i=0;i<position.count;i++){
      const bone=skinIndex.getX(i);
      if(bone!==feet[0].slot&&bone!==feet[1].slot)continue;
      const x=Math.abs(position.getX(i))-(seated?.235:.202);
      const z=position.getZ(i),y=position.getY(i);
      const fore=smoothstep(seated?.568:.183,seated?.695:.298,z);
      if(fore===0)continue;
      const ridge=.5+.5*Math.cos(91*x);
      const groove=fore*(1-ridge)**3;
      position.setZ(i,z+fore*.012*ridge-.006*groove);
      if(y>(seated?.107:.049))position.setY(i,y+.009*fore*ridge);
      color.setXYZ(i,color.getX(i)*(1-.21*groove),color.getY(i)*(1-.19*groove),color.getZ(i)*(1-.16*groove));
    }
  });
  mesh.scale.setScalar(seated?.80:.93);
  return {mesh,head,body,tail,gaze,ears,arms,feet,fingers,seated,irises,brows,eyelids,wrist,freePaw,cup,tea,face};
}

// Share the standing visitor's skin and material, but pose an independent skeleton.
function makeSledRunner(visitor){
  const mesh=visitor.mesh.clone(),bones=[];
  mesh.traverse(child=>{
    if(child.isBone)bones.push(child);
  });
  let index=0;
  visitor.mesh.traverse(child=>{
    if(!child.isBone)return;
    const copy=bones[index++];
    copy.rest=child.rest;
    copy.slot=child.slot;
  });
  bones.sort((a,b)=>a.slot-b.slot);
  mesh.skeleton=new THREE.Skeleton(bones,visitor.mesh.skeleton.boneInverses.slice());
  const runner={...visitor,mesh,running:true};
  for(const [key,value] of Object.entries(visitor)){
    if(value?.isBone)runner[key]=bones[value.slot];
    else if(Array.isArray(value))runner[key]=value.map(b=>bones[b.slot]);
  }
  for(const foot of runner.feet){
    foot.anchor=new THREE.Vector3();
    foot.rotation.order='YXZ';
  }
  return runner;
}

function makeTeetyWoo(material){
  const {root,oval,path,loft,joint,finish,eye}=courtyardSkin('teety-woo-on-sled',material);
  const fur=0xb87544,ink=0x241519,cream=0xffdfaa,brown=0x66351f,amber=0xda9659;
  const body=joint('chest',[0,.16,0],root),head=joint('head',[0,.765,.07],body);
  const gaze=joint('eyes',[0,.975,.217],head),tail=joint('tail',[0,.115,-.146],root);
  const arms=[];
  loft(body,(y,f,j)=>f>.56+.11*Math.sin(j*3+y*14)?cream:f>.36?amber:fur,[
    [-.009,0,-.045,0],[.01,.131,-.037,.135],[.069,.202,-.032,.182],
    [.156,.219,-.014,.206],[.24,.211,.006,.193],[.351,.171,.012,.163],
    [.474,.126,.018,.126],[.592,.103,.031,.102],[.71,.093,.045,.096],
    [.814,.11,.063,.105],[.875,0,.075,0]
  ],24,y=>smoothstep(.075,.45,y));
  loft(head,(y,f)=>f>.53&&y<.90?cream:f>.1?fur:brown,[
    [.737,0,.083,0],[.769,.103,.083,.117],[.82,.151,.091,.166],
    [.892,.179,.087,.191],[.966,.176,.064,.158],[1.031,.152,.047,.123],
    [1.077,.114,.038,.086],[1.111,0,.039,0]
  ],22);
  loft(head,cream,[
    [.769,0,.254,0],[.786,.08,.263,.071],[.819,.129,.268,.108],
    [.856,.135,.272,.116],[.893,.117,.276,.101],[.919,.073,.273,.069],[.934,0,.27,0]
  ],20);
  oval(head,ink,0,.846,.381,.057,.029,.012,16);
  oval(head,0xc87865,0,.832,.391,.028,.008,.003);
  oval(head,0x512a1e,0,.905,.354,.038,.021,.026,16);
  for(const s of [-1,1]){
    const face=(x,y)=>.229-.62*(y-.97)-2.89*x*x;
    eye(gaze,s,s*.083,.979,.073,.077,face,true);
    for(let j=0;j<4;j++){
      path(head,brown,[[s*(.061+j*.012),.864,.327],[s*(.164+j*.019),.814+.028*j,.296],
        [s*(.239+.035*j),.643+.061*j,.236]],[.009,.009,.002],6);
    }
    // Wind-swept fringe and irregular, layered tufts along each cheek.
    for(let j=0;j<8;j++){
      const x=s*(.013+.016*j),tip=1.17+.039*Math.sin(j*2.15+s*.97)-j*.005;
      path(head,j%3?0x844624:0x9e5f35,[[x,1.048,.109],[x+.016,1.098,.124],
        [x+.093+j*.006,tip,.063+.014*Math.cos(j)]],[.026,.021,.001],7);
      const z=.167-.032*j;
      path(head,j%3?fur:brown,[[s*.119,.928,z*.68],[s*.158,.865,z*.91],
        [s*(.194+.029*Math.cos(j*2.5)),.739+.049*Math.cos(j*2),z-.055]],[.035,.027,.001],7);
    }
    for(let j=0;j<6;j++){
      const x=.071+j*.011;
      path(head,amber,[[s*x,.872,.295-j*.008],[s*(x+.033),.851,.274-j*.011],
         [s*(x+.061),.782+.024*Math.cos(3*j),.25-j*.013]],[.016,.017,.001],6);
    }
    const arm=joint('paw'+s,[s*.115,.379,.019],body);arms.push(arm);
    path(arm,brown,[[s*.109,.392,.014],[s*.187,.335,.08],[s*.176,.29,.176],[s*.151,.271,.206]],[.048,.052,.037,.031]);
    for(let k=-1;k<=1;k++){
      const x=s*(.159+.027*k);
      path(arm,ink,[[x,.292,.19],[x,.262,.238],[x-s*.006,.213,.248]],[.018,.014,.002],6);
    }
    path(root,brown,[[s*.109,.122,.077],[s*.155,.09,.205],[s*.161,.046,.284]],[.063,.048,.033]);
    oval(root,brown,s*.165,.038,.306,.061,.036,.102);
    for(let k=-1;k<=1;k++)path(root,ink,[[s*.164+k*.026,.044,.349],[s*.164+k*.032,.022,.423]],[.017,.002],6);
    for(let j=0;j<8;j++){
      const y=.445-j*.037;
      const x=.122+.085*Math.sin(.4+j*.31);
      path(body,j%2?fur:amber,[[s*(x-.04),y,0],[s*x,y-.06,.013],[s*(x+.025+.012*Math.sin(5*j)),y-.112,-.038]],[.029,.023,.001],6);
    }
  }
  for(let j=0;j<24;j++){
    const a=j*2.39996,r=.155+.02*Math.sin(3*a);
    const x=Math.sin(a),z=Math.cos(a);
    if(z>.48)continue;
    path(body,j%4?fur:amber,[[x*r,.36,z*r],[x*(r+.033),.29,z*(r+.033)],
      [x*(r+.067),.197+.031*Math.cos(6*a),z*(r+.057)]],[.029,.021,.001],6,5);
  }
  path(tail,brown,[[0,.115,-.14],[.189,.082,-.216],[.42,.062,-.154],[.633,.057,-.047],[.765,-.201,.103]],
    [.035,.032,.026,.018,.004],10);
  const mesh=finish();mesh.scale.setScalar(.88);
  return {mesh,head,body,gaze,tail,arms};
}

function gesture(t,a,b,c,d){
  return smoothstep(a,b,t)*(1-smoothstep(c,d,t));
}

function animateMoomin(g,time,show){
  const seat=g.seated,t=time+(seat?0:2.14);
  const phase=t%21.6;
  const p=phase<10.2?phase:(phase-10.2)*.91;
  const second=phase>=10.2;
  const check=seat?gesture(p,1.22,1.64,4.63,5.43):0;
  if(seat)g.cupUp=check;
  const reach=seat?gesture(p,1.78,2.68,4.14,5.12):0;
  const contact=seat?gesture(p,2.25,2.94,4.01,4.73):0;
  const tip=seat?gesture(p,2.89,3.44,3.68,4.04):0;
  const swallow=seat?gesture(p,3.42,3.56,3.64,3.94):0;
  const relax=seat?gesture(p,4.12,4.58,4.81,5.32):0;
  const lookUp=show*(1-check);
  const wave=seat||g.running?0:gesture(t%8.1,.34,1.29,3.62,4.63);
  const turn=g.running?0:seat?gesture(p,6.44,7.23,8.16,9.27):gesture(t%8.1,4.98,5.52,6.61,7.32);
  const breath=Math.sin(t*2.04+.33*Math.sin(t*.87));
  const ease=1-.8*contact;
  g.body.scale.y=1+.012*breath*ease;
  g.body.rotation.x=.021*Math.sin(1.13*t)*ease+.041*check-.063*tip;
  g.body.rotation.z=seat?-.014*turn:.035*wave-.023*turn;
  g.head.rotation.y=(.097*Math.sin(t*.81)+.05*Math.sin(t*1.53)+(seat?-.22:.23)*turn-.24*wave)*(1-check);
  g.head.rotation.x=(seat?-.041:-.098)+.036*Math.sin(1.93*t)-lookUp*.275-.042*wave;
  g.head.rotation.x=THREE.MathUtils.lerp(g.head.rotation.x,.047-.042*reach,check);
  g.head.rotation.x=THREE.MathUtils.lerp(g.head.rotation.x,-.127-.126*tip+.017*swallow,contact);
  g.head.rotation.z=(.048*Math.sin(1.3*t)+.064*turn-.062*wave)*(1-check);
  g.tail.rotation.y=.114*Math.sin(2.15*t)+.082*wave;
  g.tail.rotation.z=(seat?.044:.082)*Math.sin(t*1.98)-wave*.094;
  const twitch=Math.pow(Math.max(0,Math.sin(1.41*t)),12);
  g.ears[0].rotation.z=twitch*.22+.13*relax;
  g.ears[1].rotation.z=-twitch*.115-.16*relax-.1*wave;

  // Fast glances lead the head. Keep each iris on the curved forehead.
  const glance=gesture(p,5.92,6.08,7.04,7.44)-.73*gesture(p,8.65,8.83,9.39,9.57);
  const dx=g.running?g.aimX:(.015*(seat?-1:1)*glance-.012*wave+.0025*Math.sin(4*t))*(1-check);
  const dy=g.running?g.aimY:.015*lookUp+.005*wave-.011*check+.002*Math.sin(2.94*t);
  const blink=t%11.1;
  const close=Math.max(g.running?g.flinch:0,gesture(blink,.52,.607,.648,.795),gesture(blink,5.97,6.047,6.09,6.22),
    gesture(blink,6.29,6.35,6.38,6.485),gesture(blink,9.67,9.75,9.79,9.94),
    seat?gesture(p,2.87,3.11,3.92,4.18):0);
  const lid=1-.985*close;
  g.gaze.matrixAutoUpdate=false;
  g.gaze.matrix.set(1,0,0,g.gaze.position.x,0,lid,0,g.gaze.position.y,
    0,.39*(1-lid),1,g.gaze.position.z-.087*smoothstep(.74,.99,close),0,0,0,1);
  g.gaze.matrixWorldNeedsUpdate=true;
  g.eyelids.position.z=g.eyelids.rest.z-g.head.rest.z-.039*(1-smoothstep(.72,.96,close));
  for(let j=0;j<2;j++){
    const iris=g.irises[j],s=j*2-1;
    const x=iris.rest.x+dx-s*.0035*check,y=iris.rest.y+dy;
    iris.position.set(x-g.gaze.rest.x,y-g.gaze.rest.y,g.face(x,y)+.035-g.gaze.rest.z);
    const brow=g.brows[j];
    const lift=.017*lookUp+.012*wave-.014*close+.013*turn*(j?1:.3)+.004*breath
      +(g.running?.014*g.attention-.006*g.effort+s*.25*g.aimX:0);
    brow.position.y=brow.rest.y-g.head.rest.y+lift;
    brow.position.z=brow.rest.z-g.head.rest.z-.58*lift;
    brow.rotation.z=s*(.13*turn-.11*wave+.08*close);
  }
  if(seat){
    // Tip about the near edge of the rim. Transform the contact point
    // from the underside of the muzzle into the common torso space.
    const cup=g.cup,angle=.035*contact+(second?.358:.395)*tip;
    const headAngle=g.head.rotation.x;
    const lipY=g.head.position.y-.154*Math.cos(headAngle)-.58*Math.sin(headAngle);
    const lipZ=g.head.position.z-.154*Math.sin(headAngle)+.58*Math.cos(headAngle);
    const rimY=.151*Math.cos(angle)-.103*Math.sin(angle);
    const rimZ=-.151*Math.sin(angle)-.103*Math.cos(angle);
    const lift=.338+.004*breath+.077*reach;
    const forward=.551+.144*reach;
    cup.position.set(.009*Math.sin(t*1.56)*(1-check),
      THREE.MathUtils.lerp(lift,lipY-rimY,contact),
      THREE.MathUtils.lerp(forward,lipZ-rimZ,contact));
    cup.rotation.x=-angle;
    const depth=.101-.004*tip;
    g.tea.position.y=depth;
    g.tea.rotation.x=angle-g.body.rotation.x;
    g.tea.scale.z=1/Math.cos(g.tea.rotation.x);
    for(let j=0;j<2;j++){
      const arm=g.arms[j],side=j*2-1;
      arm.rotation.x=-.183*reach-.135*contact-.064*tip;
      arm.rotation.y=side*(.07*reach+.056*tip);
      arm.position.z=arm.rest.z+.02*reach+.013*contact;
      arm.position.y=arm.rest.y-g.body.rest.y+.016*contact;
    }
    const swing=.087*Math.sin(t*2.63)*ease;
    g.body.rotation.z+=.009*breath*ease;
    g.head.rotation.z-=.013*breath*ease;
    g.feet[0].rotation.x=swing;g.feet[1].rotation.x=-swing;
  }else if(!g.running){
    // The upper arm leads the wave. The wrist follows the elbow and
    // turns back towards the belly as the fingers settle.
    const phase=t*5.36,swing=Math.sin(phase),follow=Math.sin(phase-.49);
    const lead=gesture(t%8.1,.19,1.05,3.54,4.36);
    g.body.rotation.y=-.095*lead;
    g.head.rotation.y+=.072*lead;
    g.head.rotation.x+=.036*wave*Math.sin(phase*.5-.4);
    const wrist=g.wrist,other=g.freePaw;
    g.arms[0].rotation.set(-.22+.07*wave,-.087*lead,.8+lead*(-1.13+.075*swing));
    wrist.parent.rotation.set(.13+.08*wave,0,2.24+wave*(-1.46+.085*swing));
    wrist.rotation.set(.15-.12*wave+.066*wave*follow,-.99+.93*wave,.23+wave*(-.385+.285*follow));
    g.arms[1].rotation.set(-.205-.042*Math.sin(1.61*t)-.18*turn,0,-.8+.048*wave);
    other.parent.rotation.set(.13+.066*turn,0,-2.24-.045*breath);
    other.rotation.set(.12+.044*breath,.98-.09*turn,-.22+.054*breath);
    for(let i=0;i<4;i++){
      const curl=.19+.041*(3-i);
      const flex=.51+.49*Math.sin(phase-.65-i*.19);
      g.fingers[i].rotation.set(curl*(1-wave)+wave*(.032+.13*flex),0,(1.5-i)*.063*wave);
      g.fingers[i+5].rotation.x=curl+.036*Math.sin(t*1.68-i*.31);
    }
    g.fingers[4].rotation.set(.08,-.28+.19*wave,.26*(1-wave)+.047*wave*swing);
    g.fingers[9].rotation.set(.08,.27,-.23+.036*breath);
  }
}

function animateCourtyardGuests(guests,time,show){
  animateMoomin(guests[0],time,show);
  animateMoomin(guests[1],time,show);
  const g=guests[2],t=time+4.92;
  const lid=1-.94*Math.max(0,1-Math.abs(t%3.76-.43)/.098);
  g.gaze.matrixAutoUpdate=false;
  g.gaze.matrix.set(1,0,0,g.gaze.position.x,0,lid,0,g.gaze.position.y,
    0,.62*(1-lid),1,g.gaze.position.z,0,0,0,1);
  g.gaze.matrixWorldNeedsUpdate=true;
  const peek=gesture(t%6.2,.22,.95,1.3,1.88);
  g.body.scale.y=1+.022*Math.sin(t*3.97);
  g.body.rotation.x=.022*Math.sin(1.3*t);
  g.head.rotation.y=.125*Math.sin(.82*t)+.073*Math.sin(1.52*t)-peek*.32;
  g.head.rotation.x=-.103+.047*Math.sin(1.87*t)-show*.27-peek*.18;
  g.head.rotation.z=.065*Math.sin(1.3*t);
  g.tail.rotation.y=.105*Math.sin(t*2.4);
  g.tail.rotation.z=.105*Math.sin(t*1.98);
  g.arms[0].rotation.x=-.32*peek;g.arms[1].rotation.x=-.15*peek;
}

// Three translucent wisps share a single draw. Sample the cup rim at
// a fixed rate so released steam stays in the air as the hands descend.
function makeTeaSteam(guest){
  const rows=31,strands=3,geo=new THREE.BufferGeometry();
  const locations=new THREE.BufferAttribute(new Float32Array(rows*strands*6),3);
  locations.setUsage(THREE.DynamicDrawUsage);
  const coords=[],indices=[];
  for(let j=0;j<strands;j++)for(let i=0;i<rows;i++){
    const k=(j*rows+i)*2;
    coords.push(-1,i/(rows-1),j,1,i/(rows-1),j);
    if(i)indices.push(k-2,k-1,k,k,k-1,k+1);
  }
  geo.setAttribute('position',locations);
  geo.setAttribute('plume',new THREE.Float32BufferAttribute(coords,3));
  geo.setIndex(indices);
  const material=new THREE.ShaderMaterial({
    uniforms:{clock:{value:0}},transparent:true,side:THREE.DoubleSide,
    depthWrite:false,forceSinglePass:true,
    vertexShader:`
      attribute vec3 plume;
      uniform float clock;
      varying vec3 vSteam;
      void main(){
        float u=plume.y,j=plume.z;
        float t=clock*2.77+j*2.14;
        float curl=sin(t-10.*u)+.46*sin(t*1.45-16.*u);
        vec3 p=position;
        p.x+=(j-1.)*.052+(.006+u*.051)*curl-.038*u;
        p.y+=u*(.5+.068*sin(t*.48))+.028*u*curl;
        p.z+=.032*u*cos(11.*u-t)+.061*u;
        vec4 mv=modelViewMatrix*vec4(p,1.);
        float width=.019+.057*u+.013*sin(9.*u-t);
        mv.x+=plume.x*width;
        gl_Position=projectionMatrix*mv;
        vSteam=vec3(plume.x,u,.6+.36*sin(t-8.*u));
      }`,
    fragmentShader:`
      varying vec3 vSteam;
      void main(){
        float u=vSteam.y;
        float edge=max(0.,1.-vSteam.x*vSteam.x);
        float fade=smoothstep(0.,.09,u)*(1.-smoothstep(.13,.99,u));
        gl_FragColor=vec4(mix(vec3(1.,.87,.69),vec3(.72,.86,1.),u),
          .32*edge*edge*fade*vSteam.z);
      }`
  });
  const steam=new THREE.Mesh(geo,material);
  steam.name='warm-tea-steam';
  steam.frustumCulled=false;
  guest.mesh.add(steam);
  const history=new Float32Array(rows*3),origin=new THREE.Vector3();
  let last=-1;
  return {update(time,visible){
    steam.visible=visible;
    if(!visible){last=-1;return;}
    material.uniforms.clock.value=time;
    const tick=Math.floor(time*30);
    if(tick===last)return;
    // The grip, body and root all use the same coordinates as the skin.
    origin.set(0,.153,.053);
    for(let b=guest.cup;b!==guest.mesh;b=b.parent){
      b.updateMatrix();origin.applyMatrix4(b.matrix);
    }
    const steps=last<0||tick<last?rows:Math.min(rows,tick-last);
    history.copyWithin(steps*3,0,3*(rows-steps));
    for(let i=0;i<steps;i++)origin.toArray(history,i*3);
    for(let i=0;i<rows;i++){
      const k=i*3;
      for(let j=0;j<strands;j++){
        const v=2*(j*rows+i);
        locations.setXYZ(v,history[k],history[k+1],history[k+2]);
        locations.setXYZ(v+1,history[k],history[k+1],history[k+2]);
      }
    }
    locations.needsUpdate=true;
    last=tick;
  }};
}

// A single snow compression map covers the square. Age only texels touched by a print.
function makeSnowTracks(){
  const width=1024,height=512,scale=width/24;
  const data=new Uint8Array(width*height),active=new Uint32Array(data.length);
  const texture=new THREE.DataTexture(data,width,height,THREE.RedFormat);
  texture.minFilter=texture.magFilter=THREE.LinearFilter;
  texture.needsUpdate=true;
  let count=0,lastFade=0,lastUpload=0,dirty=false;
  function stamp(x,z,rx,rz,yaw,weight){
    const u=width*.5+x*scale,v=(z+5)*scale,r=Math.ceil(scale*Math.max(rx,rz));
    const a=Math.sin(yaw)/scale,b=Math.cos(yaw)/scale;
    const left=Math.max(0,Math.floor(u-r)),right=Math.min(width-1,Math.ceil(u+r));
    const top=Math.max(0,Math.floor(v-r)),bottom=Math.min(height-1,Math.ceil(v+r));
    for(let i=top;i<=bottom;i++)for(let j=left;j<=right;j++){
      const dx=((j+.5-u)*b-(i+.5-v)*a)/rx,dz=((j+.5-u)*a+(i+.5-v)*b)/rz;
      const pressure=1-dx*dx-dz*dz;
      if(pressure<=0)continue;
      const k=i*width+j,value=Math.round(weight*Math.min(1,1.55*pressure));
      if(data[k]>=value)continue;
      if(!data[k])active[count++]=k;
      data[k]=value;
      dirty=true;
    }
  }
  function paw(x,z,yaw,fox){
    const a=Math.sin(yaw),b=Math.cos(yaw);
    stamp(x,z,fox?.067:.06,fox?.064:.112,yaw,211);
    for(let i=-1;i<=1;i++){
      const lead=(fox?.071:.104)-.018*Math.abs(i);
      stamp(x+lead*a+.047*i*b,z+lead*b-.047*i*a,.023,.032,yaw,178);
    }
  }
  function upload(t){
    if(t-lastFade>=.125){
      const cover=Math.round((t-lastFade)*11);
      lastFade=t;
      dirty||=count>0;
      for(let j=count-1;j>=0;j--){
        const k=active[j];
        data[k]=Math.max(0,data[k]-cover);
        if(!data[k])active[j]=active[--count];
      }
    }
    if(!dirty||t-lastUpload<.056)return;
    texture.needsUpdate=true;
    lastUpload=t;
    dirty=false;
  }
  return {texture,stamp,paw,upload};
}

function strideDistance(actor,position,next,active){
  const step=Math.hypot(next.x-position.x,next.z-position.z);
  actor.distance=active&&step<.65?(actor.distance||0)+step:0;
  return actor.distance;
}

class WinterScene {
  constructor(host, options) {
    this.host = host; this.options = options; this.motionPaused=!!options.motionPaused;this.staticPoseDirty=true;this.hasRendered=false;this.elapsed=this.motionPaused?4.05:0;this.lastFrameTime=performance.now();this.disposed = false;
    this.scene = new THREE.Scene(); this.scene.background = new THREE.Color('#03111b');
    this.scene.fog = new THREE.FogExp2(0x1b3248, .019);
    this.camera = new THREE.PerspectiveCamera(39, 1, .1, 90); this.camera.position.set(0, 5.1, 15.6);
    this.wideCamera=this.camera.position.clone();this.viewAim=new THREE.Vector3();
    this.closeCamera=new THREE.Vector3();this.viewFloor=0;this.viewMix=0;this.tracking=false;
    this.renderer = new THREE.WebGLRenderer({ antialias: false, alpha: false, powerPreference: 'high-performance' });
    this.renderPixelRatio=1;
    this.renderer.outputColorSpace = THREE.SRGBColorSpace; this.renderer.toneMapping = THREE.ACESFilmicToneMapping; this.renderer.toneMappingExposure = WINTER_LIGHTING.exposure;
    this.renderer.shadowMap.enabled = true; this.renderer.shadowMap.type = THREE.PCFShadowMap;
    this.renderer.domElement.className = 'winter-canvas'; this.renderer.domElement.setAttribute('aria-label', 'Зимняя сцена. Нажмите на героя или ёлку. Клавиши 1, 2, 3 приближают героев, 4 — ёлку. Esc возвращает общий план.');
    host.appendChild(this.renderer.domElement);
    this.world = new THREE.Group(); this.scene.add(this.world);
    this.tree = new THREE.Group(); this.tree.position.y = -.1; this.world.add(this.tree);
    this.bulbMaterials = []; this.snowSystems = []; this.pointer = new THREE.Vector2();this.pointerTarget=new THREE.Vector2();this.bulbDummy=new THREE.Object3D();this.blinkColor=new THREE.Color();
    this.initLights(); this.makeEnvironment(); this.makeBackdrop(); this.makeGround(); this.makeVillage(); this.makeTree(); this.makeGifts(); this.makeSnow(); this.makeBranchWind(); this.makeSpindrift(); this.makeWorker(); this.makeSnowSpray(); this.makeFireworkPool(); this.refreshSnowLightSources(); this.finishLocalLightMaterials();
    this.composer=new EffectComposer(this.renderer);this.composer.addPass(new RenderPass(this.scene,this.camera));this.bloomPass=new WinterBloomPass();this.composer.addPass(this.bloomPass);this.outputPass=new OutputPass();
    this.outputPass.uniforms.winterGlow={value:this.bloomPass.glow.texture};
    this.outputPass.uniforms.winterTexel={value:new THREE.Vector2(1,1)};
    this.outputPass.setSize=(w,h)=>this.outputPass.uniforms.winterTexel.value.set(1/Math.max(1,Math.floor(w)),1/Math.max(1,Math.floor(h)));
    const edgeFilter=`uniform vec2 winterTexel;
float winterLuma(vec3 rgb) {
  float y=max(0.0,dot(rgb,vec3(.2126,.7152,.0722)));
  return sqrt(y/(1.0+y));
}
vec4 winterEdge(sampler2D sceneColor,vec2 uv) {
  vec4 center=texture2D(sceneColor,uv);
  vec2 d=winterTexel;
  float nw=winterLuma(texture2D(sceneColor,uv+vec2(-d.x,d.y)).rgb);
  float ne=winterLuma(texture2D(sceneColor,uv+d).rgb);
  float sw=winterLuma(texture2D(sceneColor,uv-d).rgb);
  float se=winterLuma(texture2D(sceneColor,uv+vec2(d.x,-d.y)).rgb);
  float m=winterLuma(center.rgb);
  float low=min(m,min(min(nw,ne),min(sw,se)));
  float high=max(m,max(max(nw,ne),max(sw,se)));
  if(high-low<max(.025,.09*high))return center;
  vec2 axis=vec2((nw+ne)-(sw+se),(nw+sw)-(ne+se));
  float guard=max((nw+ne+sw+se)*.03125,.0078125);
  vec2 span=clamp(axis/(min(abs(axis.x),abs(axis.y))+guard),-6.0,6.0)*d;
  vec3 inner=.5*(texture2D(sceneColor,uv-span/6.0).rgb+texture2D(sceneColor,uv+span/6.0).rgb);
  vec3 outer=.5*inner+.25*(texture2D(sceneColor,uv-span*.5).rgb+texture2D(sceneColor,uv+span*.5).rgb);
  float y=winterLuma(outer);
  return vec4(y<low||y>high?inner:outer,center.a);
}`;
    this.outputPass.material.fragmentShader=this.outputPass.material.fragmentShader
      .replace('void main() {','uniform sampler2D winterGlow;\n'+edgeFilter+'\nvoid main() {')
      .replace('gl_FragColor = texture2D( tDiffuse, vUv );','gl_FragColor = winterEdge(tDiffuse,vUv);\ngl_FragColor.rgb += texture2D(winterGlow,vUv).rgb;');
    // The final pass goes straight to the canvas, so keep the HDR scene in the same buffer.
    this.outputPass.needsSwap=false;
    this.composer.addPass(this.outputPass);
    // Opaque HDR radiance needs RGB only. Alpha blending still uses the
    // fragment's source alpha for snow, glints and smoke.
    if(this.renderer.extensions.has('EXT_color_buffer_float')){
      for(const target of [this.composer.readBuffer,this.bloomPass.bright,this.bloomPass.glow]){
        target.texture.format=THREE.RGBFormat;
        target.texture.type=THREE.UnsignedInt101111Type;
      }
    }
    this.resizeObserver = new ResizeObserver(() => this.resize()); this.resizeObserver.observe(host);
    this.watchPixelRatio=()=>{
      this.pixelRatioMedia?.removeEventListener('change',this.watchPixelRatio);
      this.pixelRatioMedia=window.matchMedia('(resolution: '+window.devicePixelRatio+'dppx)');
      this.pixelRatioMedia.addEventListener('change',this.watchPixelRatio);
      this.resize();
    };
    this.watchPixelRatio();
    this.portraits=[...this.guests,this.tree,...this.animals];
    const canvas=this.renderer.domElement,projected=new THREE.Vector3();
    const guestAt=event=>{
      if(this.fireworkEnd||this.tracking||this.viewMix>.04)return 0;
      const r=canvas.getBoundingClientRect();
      const focal=r.height*this.camera.projectionMatrix.elements[5]*.5;
      let best=1,hit=0;
      for(let i=0;i<this.portraits.length;i++){
        const guest=this.portraits[i];
        if(guest===this.tree||!guest.mesh.parent.visible)continue;
        const {mesh}=guest,animal=i>=TREE_VIEW;
        projected.set(0,animal?.42:i===2?.53:.96,.05).applyMatrix4(mesh.matrixWorld);
        const scale=focal/Math.max(1,projected.distanceTo(this.camera.position));
        projected.project(this.camera);
        const dx=(event.clientX-r.left-(1+projected.x)*r.width*.5)/Math.max(17,scale*(animal?.32:i===2?.33:.53));
        const dy=(event.clientY-r.top-(1-projected.y)*r.height*.5)/Math.max(20,scale*(animal?.47:i===2?.57:.92));
        const d=dx*dx+dy*dy;
        if(d<best){best=d;hit=i+1;}
      }
      if(hit||this.elapsed<3.6)return hit;
      // Use the tapered silhouette in screen space, without raycasting
      // thousands of needles on every pointer movement.
      const offsetX=event.clientX-r.left,offsetY=event.clientY-r.top;
      projected.set(0,.35,0).applyMatrix4(this.tree.matrixWorld).project(this.camera);
      const bottom=(1-projected.y)*r.height*.5;
      projected.set(0,7.23,0).applyMatrix4(this.tree.matrixWorld).project(this.camera);
      const top=(1-projected.y)*r.height*.5;
      const u=(offsetY-top)/Math.max(bottom-top,1);
      const halfWidth=(bottom-top)*(.066+.334*u);
      if(u>=0&&u<=1&&Math.abs(offsetX-(1+projected.x)*r.width*.5)<halfWidth)return TREE_VIEW;
      return 0;
    };
    const selectGuest=event=>{
      if(this.fireworkEnd)return;
      if(this.tracking&&this.guestFocus)this.options.onGuest(false);
      else{
        const hit=guestAt(event);
        if(hit)this.options.onGuest(hit);
      }
    };
    const hoverGuest=event=>{
      const zoomed=this.tracking&&this.guestFocus;
      canvas.style.cursor=zoomed?'zoom-out':guestAt(event)?'zoom-in':'';
    };
    canvas.addEventListener('click',selectGuest);
    canvas.addEventListener('pointermove',hoverGuest,{passive:true});
    this.detachGuestInput=()=>{
      canvas.removeEventListener('click',selectGuest);
      canvas.removeEventListener('pointermove',hoverGuest);
    };

    this.onPointerMove = e => { const r = host.getBoundingClientRect(); this.pointerTarget.set((e.clientX - r.left) / r.width * 2 - 1, -((e.clientY - r.top) / r.height * 2 - 1)); };
    host.addEventListener('pointermove', this.onPointerMove, { passive: true });
    this.onPointerLeave=()=>this.pointerTarget.set(0,0);host.addEventListener('pointerleave',this.onPointerLeave);
    this.onVisibility=()=>{this.lastFrameTime=performance.now();if(!document.hidden)this.requestRender();};document.addEventListener('visibilitychange',this.onVisibility);
    this.onContextLost=event=>{event.preventDefault();this.contextLost=true;cancelAnimationFrame(this.frame);this.frame=0;this.environmentTarget?.dispose();this.environmentTarget=null;this.scene.environment=null;this.options.onContextLost?.();};
    this.onContextRestored=()=>{if(this.disposed)return;this.contextLost=false;this.environmentTarget?.dispose();this.makeEnvironment();this.staticPoseDirty=true;this.resize();this.lastFrameTime=performance.now();this.options.onContextRestored?.();this.requestRender();};
    this.renderer.domElement.addEventListener('webglcontextlost',this.onContextLost);this.renderer.domElement.addEventListener('webglcontextrestored',this.onContextRestored);
    this.requestRender();
  }
  requestRender() { if(!this.disposed&&!this.contextLost&&!this.frame)this.frame=requestAnimationFrame(this.animate); }
  setMotionPaused(paused) { if(this.motionPaused===paused)return;this.motionPaused=paused;this.lastFrameTime=performance.now();this.requestRender(); }
  setGarlandMode(mode) { this.garlandMode=mode;if(this.magicGain)this.magicGain.value=mode===3?.18:1;if(this.motionPaused){this.updateGarland(this.elapsed,10);this.updateSnow(this.elapsed,0);this.requestRender();} }
  initLights() {
    if(!THREE.UniformsLib.LTC_HALF_1)RectAreaLightUniformsLib.init();
    const look=WINTER_LIGHTING,sky=new THREE.HemisphereLight(look.sky,look.ground,look.skyIntensity);sky.name='winter-sky';this.scene.add(sky);
    const key=new THREE.DirectionalLight(look.moon,look.moonIntensity);key.name='moon-key';key.castShadow=true;key.shadow.autoUpdate=false;key.shadow.needsUpdate=true;key.shadow.mapSize.set(this.host.clientWidth<700?1024:2048,this.host.clientWidth<700?1024:2048);key.shadow.radius=4;key.shadow.bias=-.000045;key.shadow.normalBias=.008;key.target.position.set(0,1.6,0);key.position.set(-10.36,11.76,-14.7);this.scene.add(key,key.target);this.moonKey=key;
    const rim=new THREE.DirectionalLight(0x91afcb,look.rimIntensity);rim.name='cool-rim';rim.position.set(6,5,-5);this.scene.add(rim);
    const fill=new THREE.DirectionalLight(look.fill,look.fillIntensity);fill.name='warm-camera-fill';fill.position.set(3,4,9);this.scene.add(fill);
  }
  configureMoonLighting() {
    if(!this.moonKey)return;
    // Fixed world bounds include the entire work route, tree, presents and the
    // nearest cabins. Far scenery must not dilute foreground shadow detail.
    const key=this.moonKey,camera=key.shadow.camera,min=new THREE.Vector3(-12,-.8,-16.4),max=new THREE.Vector3(12,9.8,7.4),center=min.clone().add(max).multiplyScalar(.5);
    const mapSize=this.host.clientWidth<700?1024:2048;if(key.shadow.mapSize.x!==mapSize){key.shadow.mapSize.set(mapSize,mapSize);key.shadow.map?.dispose();key.shadow.map=null;}
    // Match the bearing, with a higher key to keep long shadows inside the village.
    const direction=this.skyUniforms.moonDirection.value.clone();
    direction.y=Math.max(.56,direction.y);
    direction.normalize();
    key.target.position.copy(center);key.position.copy(center).addScaledVector(direction,48);key.updateMatrixWorld(true);key.target.updateMatrixWorld(true);
    camera.position.copy(key.position);camera.lookAt(center);camera.updateMatrixWorld(true);
    let left=Infinity,right=-Infinity,bottom=Infinity,top=-Infinity,near=Infinity,far=0;const corner=new THREE.Vector3();
    for(const x of [min.x,max.x])for(const y of [min.y,max.y])for(const z of [min.z,max.z]){corner.set(x,y,z).applyMatrix4(camera.matrixWorldInverse);left=Math.min(left,corner.x);right=Math.max(right,corner.x);bottom=Math.min(bottom,corner.y);top=Math.max(top,corner.y);near=Math.min(near,-corner.z);far=Math.max(far,-corner.z);}
    const width=Math.ceil((right-left+2.2)*4)/4,height=Math.ceil((top-bottom+2.2)*4)/4,texelX=width/key.shadow.mapSize.x,texelY=height/key.shadow.mapSize.y,cx=Math.round((left+right)*.5/texelX)*texelX,cy=Math.round((bottom+top)*.5/texelY)*texelY;
    Object.assign(camera,{left:cx-width*.5,right:cx+width*.5,bottom:cy-height*.5,top:cy+height*.5,near:Math.max(.1,near-2),far:far+3});camera.updateProjectionMatrix();key.shadow.needsUpdate=true;
    this.moonShadowBounds={min,max,direction,texelX,texelY};
  }
  surfaceTexture(name,file,repeatX=1,repeatY=1) {
    this.surfaceTextures||=new Map();this.surfaceTasks||=[];if(this.surfaceTextures.has(name))return this.surfaceTextures.get(name);
    const placeholder=document.createElement('canvas');placeholder.width=placeholder.height=2;const ctx=placeholder.getContext('2d');ctx.fillStyle='#ffffff';ctx.fillRect(0,0,2,2);
    let texture;this.surfaceTasks.push(new Promise(resolve=>{
      texture=new THREE.TextureLoader().load(new URL('../textures/winter/'+file,import.meta.url).href,loaded=>{if(this.disposed)loaded.dispose();else{
        // The 2x2 placeholder may already own immutable GPU storage. Release
        // that allocation before uploading the decoded full-size image.
        loaded.dispose();loaded.needsUpdate=true;this.staticPoseDirty=true;this.requestRender?.();
      }resolve(true);},undefined,error=>{console.warn('Winter surface texture could not load: '+file,error);resolve(false);});
      texture.image=placeholder;texture.needsUpdate=true;
    }));
    texture.name='winter-'+name;texture.colorSpace=THREE.SRGBColorSpace;texture.wrapS=texture.wrapT=THREE.MirroredRepeatWrapping;texture.repeat.set(repeatX,repeatY);texture.anisotropy=Math.min(8,this.renderer.capabilities?.getMaxAnisotropy?.()||4);this.surfaceTextures.set(name,texture);return texture;
  }
  makeEnvironment() {
    // Broad sky/snow reflections only. The actual directional moon and local
    // lamps supply specular highlights, so there are no phantom warm spots.
    const canvas=document.createElement('canvas');canvas.width=512;canvas.height=256;const ctx=canvas.getContext('2d');
    const sky=ctx.createLinearGradient(0,0,0,256);sky.addColorStop(0,'#0d1c30');sky.addColorStop(.34,'#273f58');sky.addColorStop(.48,'#496981');sky.addColorStop(.55,'#95a5b4');sky.addColorStop(1,'#60758a');ctx.fillStyle=sky;ctx.fillRect(0,0,512,256);
    const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;texture.mapping=THREE.EquirectangularReflectionMapping;
    const generator=new THREE.PMREMGenerator(this.renderer);try{this.environmentTarget=generator.fromEquirectangular(texture);this.scene.environment=this.environmentTarget.texture;this.scene.environmentIntensity=WINTER_LIGHTING.environmentIntensity;}finally{generator.dispose();texture.dispose();}
  }
  makeBackdrop() {
    this.makeAtmosphere();
    this.snowTexture=makeSnowTexture();
    const geometry=new THREE.BufferGeometry(),positions=[],seeds=[];
    for(let i=0;i<1050;i++){
      const x=hash2(i,41)*2.9-1.45,y=hash2(i,42)*.53;
      positions.push(x*38,y*38,-38);
      seeds.push(hash2(i,43),hash2(i,44));
    }
    geometry.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));
    geometry.setAttribute('starSeed',new THREE.Float32BufferAttribute(seeds,2));
    const material=new THREE.ShaderMaterial({
      depthWrite:false,transparent:true,blending:THREE.AdditiveBlending,
      uniforms:{moonDirection:this.skyUniforms.moonDirection,time:this.skyUniforms.time,visibility:{value:.75}},
      vertexShader:`
        attribute vec2 starSeed;
        uniform float time;
        uniform vec3 moonDirection;
        varying vec3 vLight;
        void main(){
          float fire=.71+.29*sin(time*(.62+starSeed.x)+starSeed.y*86.0);
          float bright=smoothstep(.935,1.,starSeed.x);
          float clear=smoothstep(.018,.056,length(normalize(position)-moonDirection));
          vLight=mix(vec3(.44,.67,1.),vec3(1.,.79,.48),starSeed.y*starSeed.y)
              *clear*fire*(.25+bright*.92);
          gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);
          gl_Position.z=gl_Position.w;
          gl_PointSize=1.3+starSeed.x*.9+bright*6.0;
        }`,
      fragmentShader:`
        varying vec3 vLight;
        uniform float visibility;
        void main(){
          vec2 uv=abs(gl_PointCoord*2.-1.);
          float shine=exp(-dot(uv,uv)*12.)+.38*exp(-min(uv.x,uv.y)*16.)*(1.-max(uv.x,uv.y));
          gl_FragColor=vec4(vLight,visibility*shine);
        }`
    });
    this.stars=new THREE.Points(geometry,material);
    this.stars.name='winter-constellations';
    this.stars.frustumCulled=false;
    this.scene.add(this.stars);
  }
  makeGround() {
    // One continuous heightfield holds untouched snow; the shovel creates its
    // lowered lane and berms dynamically as the worker crosses it.
    this.snowTracks=makeSnowTracks();
    this.visitorShadows={value:Array.from({length:5},()=>new THREE.Vector4())};
    this.soleShadows = {value:[new THREE.Vector3(),new THREE.Vector3()]};
    const terrain = new THREE.PlaneGeometry(58, 66, 232, 264), vertices = terrain.attributes.position;
    // Preserve local contact shading as the snow builds up.
    this.snowOcclusion = new Float32Array(vertices.count);
    const colors = new Float32Array(vertices.count * 3), baseHeights = new Float32Array(vertices.count), snowRates = new Float32Array(vertices.count);
    const terrainXs = new Float32Array(vertices.count), terrainZs = new Float32Array(vertices.count);
    const laneZs = new Float32Array(vertices.count), asphaltGrit = new Float32Array(vertices.count);
    this.snowSeed=(Math.random()*0x7fffffff)>>>0;this.snowLandscape=createSnowLandscape(this.snowSeed);
    const heightAt = (x, z) => {
      const broad = .2 * Math.exp(-((z + 12) ** 2) / 180) + .12 * Math.exp(-((x + 13) ** 2 + (z + 8) ** 2) / 105) + .1 * Math.exp(-((x - 15) ** 2 + (z + 13) ** 2) / 130);
      const windDrift = .12 * Math.exp(-((z - (5.4 + 1.05 * Math.sin(x * .13))) ** 2) / 3.2) + .08 * Math.exp(-((z + 1.5 - .7 * Math.sin(x * .22)) ** 2) / 2.1);
      const fine = (valueNoise(x * .12, z * .12) - .5) * .32 + (valueNoise(x * .43, z * .39) - .5) * .12 + (valueNoise(x * 1.15, z * .96) - .5) * .025;
      const terrainNoise = .035 * Math.sin(x * .21 + Math.sin(z * .18)) + .025 * Math.sin(z * .32 - x * .14);
      const storyDrifts=(.24*Math.exp(-((x+5.8)**2/10+(z+.5)**2/16))+.29*Math.exp(-((x-5.3)**2/9+(z+1)**2/12)))*smoothstep(2.4,4.6,Math.abs(z-routeBaseZ));
      // Raised banks trace the low fences and frame compressed approaches
      // to the two doors, tapering away before the worker's route.
      let verge=0;
      if(z>-10.8&&z<1.8&&Math.abs(x)>2.4&&Math.abs(x)<15){
        const ax=Math.abs(x),distance=z+6.53-ax*.257;
        const u=smoothstep(-9.6,.25,z);
        const path=ax-(8.09-2.85*u+.28*Math.sin(u*6.28));
        const gate=smoothstep(.48,1.57,Math.abs(path));
        const wind=valueNoise(.91*x,z*.56);
        verge=gate*(.31+.34*wind)*Math.exp(-distance*distance/1.29)*smoothstep(2.4,3.75,ax)*(1-smoothstep(13,15,ax));
        verge+=(.104*gate-.071*(1-gate))*(1-smoothstep(-1.82,1.8,z))*smoothstep(-10.8,-9.2,z)*Math.exp(-path*path*.18);
      }
      const landscape=Math.max(.012,.07+verge+broad+windDrift+fine+terrainNoise+storyDrifts+this.snowLandscape.heightAt(x,z));
      const lane=routeBaseZ+.13*Math.sin(x*.19),near=1-smoothstep(.8,1.8,Math.abs(z-lane)),laneDepth=.075+.115*valueNoise(x*.48+this.snowSeed*.0001,z*.3)+.025*Math.sin(x*.7+this.snowSeed);
      return landscape*(1-near)+Math.max(.035,laneDepth)*near;
    };
    this.snowBand=0;
    this.snowBandTimes=new Float64Array(16);
    this.activeSnowBands=new Uint8Array(this.snowBandTimes.length);
    this.snowFullAt=0;
    this.snowStableFrom=Infinity;
    this.nextSnowBand=0;
    this.terrainHeightAt = heightAt;this.terrainImpressions=new Float32Array(vertices.count);
    this.pavementHeightAt=(x,z)=>.025+.006*Math.sin(x*.24)-.014*(Math.abs(z-(routeBaseZ+.13*Math.sin(x*.19)))/.96)**2;
    this.pathColumns={refill:Float32Array.from({length:233},(_,column)=>18+6*this.snowLandscape.rateAt(-29+column*.25,routeBaseZ)),swept:new Float32Array(233),clear:new Float32Array(233),pass:new Int32Array(233).fill(-1),clearedAt:new Float64Array(233).fill(-1)};
    this.terrainLaneCore=new Float32Array(vertices.count);this.terrainPavement=new Float32Array(vertices.count);
    for (let i = 0; i < vertices.count; i++) {
      const x = vertices.getX(i), z = -vertices.getY(i), y = heightAt(x, z);
      vertices.setZ(i, y);
      baseHeights[i] = y;
      snowRates[i] = .0028 * (.48 + 1.3 * valueNoise(x * .19, z * .14))*this.snowLandscape.rateAt(x,z);
      this.snowFullAt=Math.max(this.snowFullAt,.18/snowRates[i]);
      terrainXs[i] = x;
      terrainZs[i] = z;
      laneZs[i] = routeBaseZ + .13 * Math.sin(x * .19) + .045 * Math.sin(x * .61);
      const distance=Math.abs(z-laneZs[i]);this.terrainLaneCore[i]=1-smoothstep(bladeHalfWidth-.062,bladeHalfWidth+.174,distance);
      this.terrainPavement[i]=this.pavementHeightAt(x,z);
      asphaltGrit[i] = .008 * Math.sin(x * 3.1 + z * 2.7) * Math.sin(z * 4.2);
    }
    terrain.computeVertexNormals(); terrain.rotateX(-Math.PI / 2);
    const groundVertices = terrain.attributes.position, normals = terrain.attributes.normal;
    for (let i = 0; i < vertices.count; i++) {
      const y = groundVertices.getY(i), slopeShade = clamp((1 - normals.getY(i)) * .42, 0, .22), shadow = clamp((.055 - y) * .68, 0, .06) + slopeShade;
      colors[i * 3] = WINTER_LIGHTING.snowR - shadow; colors[i * 3 + 1] = WINTER_LIGHTING.snowG - shadow * .86; colors[i * 3 + 2] = WINTER_LIGHTING.snowB - slopeShade * .4;
    }
    terrain.setAttribute('color', new THREE.BufferAttribute(colors, 3));
    for(const attribute of [terrain.attributes.position,terrain.attributes.normal,terrain.attributes.color])attribute.setUsage(THREE.DynamicDrawUsage);
    const snowFieldMap=this.surfaceTexture('snow','snow-albedo-v1-q95.webp',26,29.6),asphaltMap=this.surfaceTexture('asphalt','asphalt-albedo-v1-q95.webp'),snowMicro=makeCraftSnowMicroTexture();this.snowMicroTexture=snowMicro;
    this.terrainCleared=new Float32Array(vertices.count);terrain.setAttribute('winterCleared',new THREE.BufferAttribute(this.terrainCleared,1).setUsage(THREE.DynamicDrawUsage));
    terrain.setAttribute('windowLight',new THREE.BufferAttribute(new Float32Array(vertices.count),1));
    this.lanternPools = {value: [new THREE.Vector4(), new THREE.Vector4()]};
    const snowMaterial=new THREE.MeshStandardMaterial({color:0xffffff,vertexColors:true,map:snowFieldMap,bumpMap:snowMicro,bumpScale:.008,roughness:.96,metalness:0,envMapIntensity:.8});
    snowMaterial.name='snow-and-wet-asphalt';snowMaterial.onBeforeCompile=shader=>{
      shader.uniforms.winterAsphaltMap={value:asphaltMap};
      shader.uniforms.winterLanternPools = this.lanternPools;
      shader.uniforms.winterSoles = this.soleShadows;
      shader.uniforms.visitorShadows=this.visitorShadows;
      shader.uniforms.packedTracks={value:this.snowTracks.texture};
      shader.vertexShader='attribute float winterCleared; varying float vWinterCleared; varying vec2 vWinterGroundXZ;\n'+shader.vertexShader.replace('#include <begin_vertex>','#include <begin_vertex>\nvWinterCleared=winterCleared;vWinterGroundXZ=(modelMatrix*vec4(transformed,1.0)).xz;');
      shader.fragmentShader='uniform vec3 winterSoles[2]; uniform sampler2D winterAsphaltMap; varying float vWinterCleared; varying vec2 vWinterGroundXZ;\n'+shader.fragmentShader;
      shader.vertexShader = 'uniform vec4 visitorShadows[5]; varying float visitorShade; attribute float windowLight; uniform vec4 winterLanternPools[2]; varying float vWinterLanternWash;\n' + shader.vertexShader
        .replace('vWinterGroundXZ=(modelMatrix*vec4(transformed,1.0)).xz;', `vWinterGroundXZ=(modelMatrix*vec4(transformed,1.0)).xz;
visitorShade=0.0;
for(int j=0;j<5;j++){
  vec4 v=visitorShadows[j];
  vec2 d=(vWinterGroundXZ-v.xy)*v.z;
  float spot=max(0.0,1.0-dot(d,d));
  visitorShade+=v.w*spot*spot;
}
vWinterLanternWash = windowLight;
for (int i = 0; i < 2; i++) {
  vec4 pool = winterLanternPools[i];
  vec2 offset = (vWinterGroundXZ - pool.xy) * vec2(.255,.245);
  float extent = max(0.0, 1.0 - dot(offset, offset));
  vWinterLanternWash += pool.z * extent * extent;
}
`);
      shader.fragmentShader = 'uniform sampler2D packedTracks; varying float visitorShade; varying float vWinterLanternWash;\n' + shader.fragmentShader
        .replace('#include <emissivemap_fragment>', `#include <emissivemap_fragment>
totalEmissiveRadiance += (diffuseColor.rgb * vec3(1.0,.62,.27)) * vWinterLanternWash *
  (1.0 - .64 * clamp(vWinterCleared,0.0,1.0));
`);
      const sample=THREE.ShaderChunk.map_fragment.replace('diffuseColor *= sampledDiffuseColor;',`
float winterRoadClear=clamp(vWinterCleared,0.0,1.0);
vec2 roadUV=vWinterGroundXZ*.45;
vec2 roadDx=dFdx(roadUV),roadDy=dFdy(roadUV);
vec3 roadGrain=vec3(0.0);
if(winterRoadClear>0.0){
  roadGrain=textureGrad(winterAsphaltMap,roadUV,roadDx,roadDy).rgb;
  sampledDiffuseColor.rgb=mix(sampledDiffuseColor.rgb,roadGrain*1.65,winterRoadClear);
}
diffuseColor *= sampledDiffuseColor;
vec2 packedUV=(vWinterGroundXZ+vec2(12.,5.))/vec2(24.,12.);
float imprint=texture2D(packedTracks,packedUV).r*(1.0-winterRoadClear);
imprint*=smoothstep(0.,.04,min(min(packedUV.x,1.-packedUV.x),min(packedUV.y,1.-packedUV.y)));
diffuseColor.rgb*=max(.33,1.0-visitorShade)*(1.-vec3(.39,.31,.22)*imprint);
if (abs(vWinterGroundXZ.y-3.75)<.95) {
  for (int i=0;i<2;i++) {
    vec2 delta=(vWinterGroundXZ-winterSoles[i].xy)*vec2(3.05,4.1);
    float shade=max(0.0,1.0-dot(delta,delta));
    diffuseColor.rgb*=1.0-winterSoles[i].z*shade*shade;
  }
}`);
      shader.fragmentShader=shader.fragmentShader.replace('#include <map_fragment>',sample)
        .replace('#include <roughnessmap_fragment>',`#include <roughnessmap_fragment>
roughnessFactor=mix(roughnessFactor,.64+.16*roadGrain.g,winterRoadClear);`)
        .replace('#include <normal_fragment_maps>',`vec3 winterGroundNormal=normal;
#include <normal_fragment_maps>
#ifdef USE_BUMPMAP
float lane=3.75+.13*sin(vWinterGroundXZ.x*.19);
float scrape=sin((vWinterGroundXZ.y-lane)*116.0+.25*sin(vWinterGroundXZ.x*2.0));
float height=roadGrain.g*.004+scrape*.0004;
vec2 roadSlope=vec2(dFdx(height),dFdy(height));
vec3 roadNormal=perturbNormalArb(-vViewPosition,winterGroundNormal,roadSlope,faceDirection);
if(winterRoadClear>0.0)normal=normalize(mix(normal,roadNormal,winterRoadClear));
vec2 dentSlope=-.018*vec2(dFdx(imprint),dFdy(imprint));
if(imprint>.001)normal=perturbNormalArb(-vViewPosition,normal,dentSlope,faceDirection);
#endif`);
    };snowMaterial.customProgramCacheKey=()=> 'nytree-snow-asphalt-lantern-v4';
    const floor=new THREE.Mesh(terrain,snowMaterial);floor.position.y=-.25;floor.receiveShadow=true;floor.renderOrder=10;this.scene.add(floor);this.floor=floor;
    this.terrainGeometry = terrain; this.terrainBaseHeights = baseHeights; this.terrainColors = colors; this.terrainSnowRates=snowRates;this.terrainAccumulation=new Float32Array(vertices.count);
    this.terrainXs = terrainXs; this.terrainZs = terrainZs; this.terrainLaneZs = laneZs; this.terrainAsphaltGrit=asphaltGrit;
    this.terrainPacked = new Float32Array(vertices.count); this.terrainDeposits = new Float32Array(vertices.count); this.lastTerrainUpdate = 0;
    this.terrainTargetHeights=Float32Array.from({length:vertices.count},(_,i)=>groundVertices.getY(i));this.terrainTargetColors=colors.slice();this.terrainSmoothMask=new Uint8Array(vertices.count);this.terrainSmoothIndices=[];
    for(let i=0;i<vertices.count;i++)if(Math.abs(terrainXs[i])<9&&Math.abs(terrainZs[i]-laneZs[i])<2.25){this.terrainSmoothMask[i]=1;this.terrainSmoothIndices.push(i);}

    const path=this.terrainSmoothIndices;
    this.keepSnowActive(Math.floor(path[0]/233),Math.floor(path.at(-1)/233));
    this.makeFootprints();
    const base = new THREE.Mesh(new THREE.CylinderGeometry(1.7, 2.15, .22, 48), new THREE.MeshStandardMaterial({ color: WINTER_LIGHTING.snow, roughness: .96 })); base.position.set(0, -.12, 0); base.receiveShadow = true; this.tree.add(base);
  }
  groundAt(x,z) {
    if(!this.terrainGeometry)return -.25+this.terrainHeightAt(x,z);
    const fx=clamp((x+29)*4,0,232),fz=clamp((z+33)*4,0,264),a=Math.min(231,Math.floor(fx)),b=Math.min(263,Math.floor(fz)),u=fx-a,v=fz-b,p=this.terrainGeometry.attributes.position;
    const h00=p.getY(b*233+a),h10=p.getY(b*233+a+1),h01=p.getY((b+1)*233+a),h11=p.getY((b+1)*233+a+1);
    // Match the two actual rendered triangles instead of a bilinear surface.
    return -.25+(u+v<=1?h00+(h10-h00)*u+(h01-h00)*v:h11+(h01-h11)*(1-u)+(h10-h11)*(1-v));
  }
  pathClearAt(x){const a=clamp((x+29)*4,0,232),i=Math.min(231,Math.floor(a)),u=a-i;return this.pathColumns.clear[i]*(1-u)+this.pathColumns.clear[i+1]*u;}
  terrainSnowAt(x,z) { const column=clamp(Math.round((x+29)/58*232),0,232),row=clamp(Math.round((z+33)/66*264),0,264);return this.terrainAccumulation[row*233+column]||0; }
  registerFootprint(foot,motion) {
    if(!this.terrainImpressions||this.elapsed-foot.lastPrint<.3)return;
    const center=foot.soleOffset.clone().applyMatrix4(foot.bone.matrixWorld),snowDepth=this.groundAt(center.x,center.z)-(-.25+this.pavementHeightAt(center.x,center.z));
    if(snowDepth<.012||this.pathClearAt(center.x)>.87)return;
    const toes=this.riggedBones.get('toes'+foot.side),direction=toes?toes.getWorldPosition(new THREE.Vector3()).sub(foot.bone.getWorldPosition(new THREE.Vector3())):new THREE.Vector3(Math.sin(motion.yaw),0,Math.cos(motion.yaw));
    const turn=Math.atan2(direction.x,direction.z),depth=Math.min(.017,snowDepth*.16),slot=(this.footprintCursor++)%64;
    this.footprintData[slot]={x:center.x,z:center.z,born:this.elapsed,turn,depth,side:foot.side,width:foot.soleWidth,length:foot.soleLength};foot.lastPrint=this.elapsed;
    const c=Math.cos(turn),s=Math.sin(turn),radius=.35;
    const left=clamp(Math.floor((center.x-radius+29)*4),0,232),right=clamp(Math.ceil((center.x+radius+29)*4),0,232),back=clamp(Math.floor((center.z-radius+33)*4),0,264),front=clamp(Math.ceil((center.z+radius+33)*4),0,264);
    this.keepSnowActive(back,front);
    const cells=[];let peak=0;
    for(let row=back;row<=front;row++)for(let col=left;col<=right;col++){
      const dx=-29+col*.25-center.x,dz=-33+row*.25-center.z,u=(dx*c-dz*s)/(foot.soleWidth*.52||.13),v=(dx*s+dz*c)/(foot.soleLength*.52||.225),w=Math.exp(-2*(u*u+v*v));
      if(w>.008){cells.push([row*233+col,w]);peak=Math.max(peak,w);}
    }
    for(const [i,w] of cells)this.terrainImpressions[i]=Math.max(this.terrainImpressions[i],depth*w/Math.max(.25,peak));
  }

  makeFootprints() {
    // A small live height texture drapes every tread over the same triangles as
    // the snowfield. All 64 impressions still share a single instanced draw.
    const width=73,height=25,data=new Float32Array(width*height),texture=new THREE.DataTexture(data,width,height,THREE.RedFormat,THREE.FloatType);
    texture.minFilter=texture.magFilter=THREE.NearestFilter;texture.generateMipmaps=false;
    this.footprintSurface={data,texture,width,height,minColumn:80,minRow:136};this.footprintHeightTexture=texture;
    const geometry=new THREE.PlaneGeometry(.24,.43,10,18);geometry.rotateX(-Math.PI/2);
    this.footprintOpacity=new Float32Array(64);geometry.setAttribute('footprintOpacity',new THREE.InstancedBufferAttribute(this.footprintOpacity,1).setUsage(THREE.DynamicDrawUsage));
    const map=makeCraftFootprintTexture(),material=new THREE.MeshStandardMaterial({color:0xe4edf1,map,bumpMap:map,bumpScale:.006,roughness:.98,metalness:0,transparent:true,opacity:.78,depthWrite:false,polygonOffset:true,polygonOffsetFactor:-1,polygonOffsetUnits:-1});
    material.onBeforeCompile=shader=>{
      shader.uniforms.winterGroundMap={value:texture};
      const header=`uniform sampler2D winterGroundMap;
attribute float footprintOpacity;
varying float vFootprintOpacity;
float winterFootHeight(vec2 xz){
  vec2 grid=clamp((xz-vec2(-9.0,1.0))/.25,vec2(0.0),vec2(72.0,24.0));
  vec2 base=min(floor(grid),vec2(71.0,23.0)),uv=(base+.5)/vec2(73.0,25.0),stepUV=1.0/vec2(73.0,25.0),f=grid-base;
  float a=texture2D(winterGroundMap,uv).r,b=texture2D(winterGroundMap,uv+vec2(stepUV.x,0.0)).r;
  float c=texture2D(winterGroundMap,uv+vec2(0.0,stepUV.y)).r,d=texture2D(winterGroundMap,uv+stepUV).r;
  return f.x+f.y<=1.0?a+(b-a)*f.x+(c-a)*f.y:d+(c-d)*(1.0-f.x)+(b-d)*(1.0-f.y);
}
`;
      shader.vertexShader=header+shader.vertexShader
        .replace('#include <beginnormal_vertex>',`#include <beginnormal_vertex>
vec3 winterFootPosition=(modelMatrix*instanceMatrix*vec4(position,1.0)).xyz;
vec3 winterFootNormal=normalize(vec3(winterFootHeight(winterFootPosition.xz-vec2(.06,0.0))-winterFootHeight(winterFootPosition.xz+vec2(.06,0.0)),.12,winterFootHeight(winterFootPosition.xz-vec2(0.0,.06))-winterFootHeight(winterFootPosition.xz+vec2(0.0,.06))));
objectNormal=vec3(dot(instanceMatrix[0].xyz,winterFootNormal),dot(instanceMatrix[1].xyz,winterFootNormal),dot(instanceMatrix[2].xyz,winterFootNormal));`)
        .replace('#include <begin_vertex>',`#include <begin_vertex>
vec3 winterPrintWorld=(modelMatrix*instanceMatrix*vec4(transformed,1.0)).xyz;
vec2 winterBoot=uv*2.0-1.0;
float winterRim=exp(-pow((length(winterBoot*vec2(1.15,1.02))-.79)*14.0,2.0));
transformed.y+=winterFootHeight(winterPrintWorld.xz)+.003+.005*winterRim*footprintOpacity-winterPrintWorld.y;
vFootprintOpacity=footprintOpacity;`);
      shader.fragmentShader='varying float vFootprintOpacity;\n'+shader.fragmentShader.replace('#include <map_fragment>','#include <map_fragment>\ndiffuseColor.a*=vFootprintOpacity;');
    };material.customProgramCacheKey=()=> 'nytree-grounded-footprints-v2';
    this.footprints=new THREE.InstancedMesh(geometry,material,64);this.footprints.count=0;this.footprints.frustumCulled=false;this.footprints.receiveShadow=true;this.footprints.instanceMatrix.setUsage(THREE.DynamicDrawUsage);this.scene.add(this.footprints);
    this.footprintDummy=new THREE.Object3D();this.footprintData=[];this.footprintCursor=0;this.updateFootprintSurface();
  }
  updateFootprintSurface() {
    const field=this.footprintSurface,p=this.terrainGeometry?.attributes.position;if(!field||!p)return;
    for(let row=0;row<field.height;row++)for(let column=0;column<field.width;column++)field.data[row*field.width+column]=this.floor.position.y+p.getY((row+field.minRow)*233+column+field.minColumn);
    field.texture.needsUpdate=true;
  }
  updateFootprints(t) {
    if(!this.footprints)return;
    const count=Math.min(64,this.footprintData.length);this.footprints.count=count;if(!count)return;
    let transformsChanged=false,visible=false;
    for(let i=0;i<count;i++){
      const print=this.footprintData[i],age=t-print.born,cover=1-this.pathClearAt(print.x);
      // Snow covers a full-size impression; it does not shrink the boot print.
      this.footprintOpacity[i]=(1-smoothstep(10,32,age))*smoothstep(.04,.3,cover);
      if(this.footprintOpacity[i]>.001)visible=true;
      if(!print.uploaded){const d=this.footprintDummy;d.position.set(print.x,0,print.z);d.rotation.set(0,print.turn,0);d.scale.set((print.width||.216)/(.24*.69),1,(print.length||.387)/(.43*.86));d.updateMatrix();this.footprints.setMatrixAt(i,d.matrix);print.uploaded=true;transformsChanged=true;}
    }
    this.footprints.geometry.attributes.footprintOpacity.needsUpdate=true;
    if(transformsChanged)this.footprints.instanceMatrix.needsUpdate=true;
    if(visible)this.updateFootprintSurface();else this.footprints.count=0;
  }
  makeAlpineValley() {
    const task=prepareAlps(this.renderer.capabilities.maxTextureSize);
    this.cancelAlps=task.cancel;
    this.surfaceTasks.push(task.ready.then(data=>{
      if(!data||this.disposed)return false;
      this.scene.add(makeAlpinePass(data,this.skyUniforms));
      this.staticPoseDirty=true;
      this.requestRender();
      return true;
    }));
    const paint=new THREE.Color();
    // Scalloped, snow-laden skirts in two shared meshes, one for each depth.
    for(const near of [false,true]){
      const pos=[],tints=[],faces=[];
      const grow=(x,z,H,R,seed)=>{
        const foot=this.groundAt(x,z)-.12;
        const levels=near?8:5,segments=near?32:8;
        const hue=hash2(x,z);
        for(let tier=0;tier<levels;tier++){
          const u=tier/levels,y=foot+H*(.06+u*.91);
          const span=R*Math.pow(1-u,.79),turn=seed+2.4*tier;
          const thick=H*(1-.50*u)/levels;
          const top=tier===levels-1?foot+H:y+2.55*thick;
          const shift=R*.09*u*u*Math.sin(seed);
          const first=pos.length/3;
          for(let i=0;i<segments;i++){
            const a=i*Math.PI*2/segments+turn;
            const noise=hash2(i+seed,tier+11);
            const tip=i%2===0?1:.68,reach=span*tip*(.80+.32*noise);
            const overhang=.17+.20*hash2(i,seed+tier);
            const dy=thick*(noise*.57-.24+.56*(1-tip));
            const snowline=.78+.22*hash2(i+14,tier+seed);
            for(let rim=0;rim<4;rim++){
              const r=rim===0?reach:rim===1?reach*snowline:rim===2?reach*.72:0;
              const h=rim===3?top:y+dy+(rim===0?0:rim===1?overhang:.66)*thick;
              pos.push(x+shift+Math.cos(a)*r,h,z+Math.sin(a)*r);
              const tone=(.61+.29*noise+.1*hue)*(.82-.18*Math.cos(a));
              paint.set(rim<=1?(near?0x163d3d:0x172e44):(near?0x89a6be:0x51708b));
              paint.multiplyScalar(tone*(rim===2?.92:1));
              tints.push(paint.r,paint.g,paint.b);
            }
            const k=first+i*4,l=first+((i+1)%segments)*4;
            faces.push(k,k+1,l,l,k+1,l+1,k+1,k+2,l+1,l+1,k+2,l+2,k+2,k+3,l+2);
          }
        }
      };
      if(near){
        [[-12.7,-11,4.4,1.4],[-11.7,-8.7,2.7,1.05],[-5.0,-11.7,3.15,1.08],
         [-4.1,-12.1,1.8,.7],[5.3,-12,3.75,1.24],[4.1,-11,2.05,.86],
         [12.35,-10.4,4.1,1.35],[11.65,-8.5,2.1,.85],[-4.22,-7.25,2.68,.98],
         [4.75,-7.05,2.61,.94],[-10.4,-4.5,3.35,1.1],[10.7,-4.25,3.8,1.21],
         [-15,-5.9,4.5,1.35],[14.76,-6.3,4.2,1.52],[-17.86,-7.6,3.2,1.17],[17.32,-7.4,3.7,1.3],
         [-20,-6.2,5.6,1.81],[19.8,-6,5.81,1.76],[-23,-8,6.67,2.04],[23.1,-9,5.7,2.08]]
          .forEach((spec,i)=>grow(...spec,i+4));
      }else{
        for(let i=0;i<65;i++){
          const x=-43+i*1.345+hash2(i,2)*.87;
          const h=3.8+hash2(3,i)*3.3+1.3*Math.sin(x*.51);
          grow(x,-35+hash2(i,13)*2.5,h,h*(.15+.09*hash2(i,7)),i+39);
        }
      }
      const geometry=new THREE.BufferGeometry();
      geometry.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));
      geometry.setAttribute('color',new THREE.Float32BufferAttribute(tints,3));
      geometry.setIndex(faces);
      const mesh=new THREE.Mesh(geometry,new THREE.MeshBasicMaterial({vertexColors:true,side:THREE.DoubleSide}));
      mesh.renderOrder=near?2:5;
      mesh.name=near?'courtyard-firs':'valley-firs';
      mesh.castShadow=near;this.scene.add(mesh);
    }
  }

  makeVillageSquare() {
    // Use one finish for painted wood, ironwork and snow and a second for
    // lit glass. Static pieces are merged per side by batchStaticMeshes.
    const solid=new THREE.MeshStandardMaterial({vertexColors:true,roughness:.81});
    solid.userData.shellLit=true;
    const lit=new THREE.MeshBasicMaterial({vertexColors:true});
    const shapes=new Map(),up=new THREE.Vector3(0,1,0);
    const part=(parent,shape,color,x,y,z,w,h,d,glow=0)=>{
      // Tint the trim once before batching. Quantize to reuse geometry across cabins.
      let warmth=0;
      if(!glow&&parent.userData.wallHeight){
        const {width,wallHeight}=parent.userData,dx=Math.abs(x);
        const falloff=(u,v)=>Math.exp(-((dx-u)**2+(y-v)**2)*1.48);
        warmth=Math.round(10*(.84*falloff(.68,2.04)+.58*falloff(width*.28,1.55)
          +.35*falloff(0,wallHeight+.63)))/10;
      }
      const key=shape+'-'+color+'-'+glow+'-'+warmth;
      if(!shapes.has(key)){
        const g=shape==='box'?new THREE.BoxGeometry():
          shape==='ball'?new THREE.SphereGeometry(1,16,10):
          shape==='ring'?new THREE.TorusGeometry(1,.102,6,36):
          shape==='roof'?new THREE.CylinderGeometry(.035,1,1,4):
          shape==='tip'?new THREE.CylinderGeometry(.02,1,1,10):
          new THREE.CylinderGeometry(1,1,1,12);
        const c=new THREE.Color(color).multiplyScalar(glow||1),arr=new Float32Array(g.attributes.position.count*3);
        if(warmth)c.multiply(new THREE.Color(1+3*warmth,1+1.6*warmth,1+.5*warmth));
        for(let i=0;i<arr.length;i+=3)c.toArray(arr,i);
        g.setAttribute('color',new THREE.BufferAttribute(arr,3));shapes.set(key,g);
      }
      const p=new THREE.Mesh(shapes.get(key),glow?lit:solid);
      p.position.set(x,y,z);p.scale.set(w,h,d);p.castShadow=p.receiveShadow=!glow;parent.add(p);
      return p;
    };
    const group=(x,z,yaw=0)=>{
      const g=new THREE.Group();g.position.set(x,this.groundAt(x,z),z);g.rotation.y=yaw;this.scene.add(g);return g;
    };
    const line=(parent,c,a,b,r)=>{
      const v=new THREE.Vector3(...a),delta=new THREE.Vector3(...b).sub(v);
      v.addScaledVector(delta,.5);
      const rod=part(parent,'pole',c,v.x,v.y,v.z,r,delta.length(),r);
      rod.quaternion.setFromUnitVectors(up,delta.normalize());return rod;
    };
    const snow=0xe1f0ff,iron=0x293d4c,gold=0xe3ac59,brick=0xbd4039,pine=0x28605b,oak=0x885537;
    const tower=group(6.58,-27.5,-.14);
    tower.name='village-clocktower';
    const base=0x8a7980,trim=0xcac0a6;
    part(tower,'box',base,0,3.05,0,2.15,6.55,2.15);
    for(const sx of [-1,1])for(const sz of [-1,1]){
      part(tower,'box',trim,sx*1.04,3.12,sz*1.04,.21,6.38,.21);
    }
    for(const y of [3.84,6.15,6.42]){
      part(tower,'box',trim,0,y,0,2.56,.21,2.56);
      part(tower,'box',snow,0,y+.14,0,2.6,.08,2.6);
    }
    for(const x of [-.5,0,.5]){
      part(tower,'box',iron,x,2.66,1.10,.33,1.24,.09);
      part(tower,'box',0xffbd6b,x,2.67,1.16,.17,.99,.05,1.8);
    }
    for(const [y,r,h,c] of [[7.72,2.08,2.55,iron],[7.93,1.90,2.44,snow]]){
      part(tower,'roof',c,0,y,0,r,h,r).rotation.y=Math.PI/4;
    }
    part(tower,'pole',gold,0,9.3,0,.039,.82,.039);
    part(tower,'ball',gold,0,9.65,0,.14,.14,.14,1);
    const face=new THREE.Group();face.position.set(0,5.04,1.14);tower.add(face);
    part(face,'pole',0xffc76d,0,0,0,.85,.1,.85,2.5).rotation.x=Math.PI/2;
    part(face,'ring',gold,0,0,.07,.858,.858,.858);
    for(let i=0;i<12;i++){
      const a=i*Math.PI/6;
      part(face,'box',iron,.664*Math.sin(a),.664*Math.cos(a),.068,.06,i%3?.104:.195,.03).rotation.z=-a;
    }
    this.clockHands=[.41,.61].map((len,i)=>{
      const p=part(face,'box',0x140f16,0,0,.11+i*.025,i?.058:.095,len,.03);
      p.name=i?'clock-minutes':'clock-hours';p.castShadow=false;return p;
    });
    part(face,'ball',iron,0,0,.16,.082,.082,.055);
    this.updateClockTower();
    this.clockTower=tower;
    this.towerBase=tower.position.y;
    // The hands stay separate and turn in the local plane of the dial.
    this.batchStaticMeshes([...face.children].filter(child=>!this.clockHands.includes(child)),face);
    this.batchStaticMeshes(tower.children.filter(child=>child!==face),tower);

    for(const house of this.timberHouses){
      const {depth,seed,width,wallHeight}=house.userData,front=depth/2;
      const color=[brick,0x47668c,pine,pine,brick,0x8d5339][seed];
      const cream=0xf0d1a0;
      const shop=seed===0||seed===3;
      const attY=wallHeight+.63;
      const glass=seed%2?0xffab56:0xffc36a;
      part(house,'pole',glass,0,attY,front+.13,.31,.072,.31,1.8).rotation.x=Math.PI/2;
      part(house,'ring',cream,0,attY,front+.18,.347,.347,.347);
      part(house,'ring',oak,0,attY,front+.19,.293,.293,.21);
      for(let j=0;j<4;j++){
        part(house,'box',oak,0,attY,front+.195,.023,.59,.029).rotation.z=j*Math.PI/4;
      }
      part(house,'ring',gold,0,attY,front+.22,.118,.118,.16);
      part(house,'box',oak,0,wallHeight+.07,front+.12,width,.13,.14);
      part(house,'box',cream,0,wallHeight+.11,front+.192,width,.03,.016);
      if(shop){
        for(const y of [2.44,2.76])part(house,'box',gold,0,y,front+.15,1.53,.022,.046);
        for(const s of [-1,1]){
          part(house,'box',gold,s*.75,2.6,front+.15,.024,.32,.045);
          part(house,'box',gold,s*.94,2.60,front+.149,.117,.117,.045).rotation.z=.785;
          part(house,'box',oak,s*.55,2.89,front+.14,.046,.265,.065);
          part(house,'box',cream,s*1.72,2.60,front+.118,.97,.034,.033);
          for(let j=-1;j<2;j++){
            const l=j===0?.146:.065;
            part(house,'box',cream,s*1.72+j*.22,2.60,front+.141,l,l,.038).rotation.z=.785;
          }
        }
        // Recessed door panels and turned brass fittings.
        for(const s of [-1,1]){
          part(house,'box',oak,.30*s,.628,front+.099,.034,.638,.03);
          part(house,'box',oak,0,.628+s*.32,front+.10,.63,.036,.03);
        }
        part(house,'ball',gold,.268,1.14,front+.127,.048,.048,.044);
        part(house,'box',gold,.30,1.14,front+.153,.15,.025,.02);
      }
      for(const sign of [-1,1]){
        const wx=sign*width*.28;
        for(const side of [-1,1]){
          const sx=wx+side*.77;
          part(house,'box',color,sx,1.55,front+.145,.29,1.23,.065);
          for(const y of [1.11,1.99])part(house,'box',cream,sx,y,front+.185,.27,.05,.026);
          if(shop){
            for(const dx of [-.052,.052])part(house,'box',oak,sx+dx,1.55,front+.18,.009,.82,.014);
            part(house,'box',gold,sx,1.55,front+.192,.105,.105,.026).rotation.z=.785;
          }
        }
        part(house,'box',cream,wx,2.234,front+.137,1.46,.092,.18);
        part(house,'box',snow,wx,2.307,front+.15,1.5,.062,.19);
        part(house,'box',color,wx,.84,front+.18,1.31,.17,.27);
        part(house,'box',snow,wx,.945,front+.20,1.34,.061,.31);
        const px=sign*.682;
        part(house,'box',iron,px,2.21,front+.21,.197,.09,.25);
        part(house,'box',0xffc366,px,2.04,front+.23,.145,.26,.14,3.3);
        part(house,'box',iron,px,1.89,front+.23,.18,.055,.18);
        if(!shop)continue;
        part(house,'roof',iron,px,2.29,front+.23,.168,.132,.168).rotation.y=Math.PI/4;
        for(const s of [-1,1])part(house,'box',iron,px+.073*s,2.04,front+.304,.016,.276,.016);
        // Fir sprays and berries spill over the snowy window box.
        for(let j=-5;j<=5;j++){
          const x=wx+j*.116,y=.918+.028*Math.cos(j*2.7+seed);
          const sprig=part(house,'tip',j%2?0x388361:0x215d43,x,y,front+.34,.083,.32,.08);
          sprig.rotation.set(1.86+.25*Math.sin(j),0,-j*.21);
          if(j%2===0){
            part(house,'ball',brick,x,y+.012,front+.425,.047,.046,.045);
            part(house,'ball',snow,x-.066,y+.053,front+.346,.087,.032,.069);
          }
        }
      }
      part(house,'box',color,0,1.13,front+.07,.84,1.93,.033);
      for(const side of [-1,1])part(house,'box',cream,side*.475,1.15,front+.135,.062,2.03,.075);
    }
    for(const side of [-1,1]){
      const post=group(side*9.2,.7);
      for(const [y,r,h,c] of [[.24,.215,.72,iron],[.61,.16,.14,gold],[2.58,.105,.095,gold],[3.34,.125,.10,gold],[3.48,.075,.19,iron]]){
        part(post,'pole',c,0,y,0,r,h,r);
      }
      part(post,'ball',snow,0,3.57,0,.12,.072,.12);
      part(post,'roof',snow,-side*.47,3.38,0,.327,.17,.327).rotation.y=Math.PI/4;
      line(post,iron,[0,2.67,0],[-side*.29,3.22,0],.03);
      part(post,'ring',iron,-side*.124,3.10,0,.112,.112,.112);
      // Follow the actual snow elevation at every post. Leave the two
      // entries open and keep the worker's full shovel swing clear.
      for(const [start,end,z0,z1,n] of [[3.15,6.24,-5.7,-4.95,3],[8.25,13.58,-4.6,-3.05,5],[14.3,22.8,-3.1,-5.66,7]]){
        let last;
        for(let i=0;i<=n;i++){
          const u=i/n,x=side*(start+u*(end-start)),z=z0+(z1-z0)*u,y=this.groundAt(x,z);
          part(this.scene,'box',oak,x,y+.38,z,.146,1.10,.146);
          part(this.scene,'ball',snow,x,y+.935,z,.138,.095,.126);
          if(last){
            const [a,b,c]=last;
            for(const h of [.36,.71,.787]){
              const rail=part(this.scene,'box',h>.75?snow:oak,(x+a)/2,(y+b)/2+h,(z+c)/2,Math.hypot(x-a,y-b,z-c)+.045,h>.75?.068:.108,.103);
              rail.quaternion.setFromUnitVectors(new THREE.Vector3(1,0,0),new THREE.Vector3(x-a,y-b,z-c).normalize());
            }
          }
          last=[x,y,z];
        }
      }
    }
    this.dressCourtyard(group,part,line);
  }
  updateClockTower() {
    const minute=Math.floor(Date.now()/60000);
    if(minute===this.clockMinute)return;
    this.clockMinute=minute;
    const now=new Date(minute*60000),m=now.getMinutes();
    const angles=[(now.getHours()%12+m/60)*Math.PI/6,m*Math.PI/30];
    this.clockHands.forEach((hand,i)=>{
      const a=angles[i],radius=hand.scale.y*.44;
      hand.rotation.z=-a;hand.position.x=radius*Math.sin(a);hand.position.y=radius*Math.cos(a);
    });
  }

  dressCourtyard(group,part,line) {
    const snow=0xf3f8fc,coal=0x20202a,red=0xe43d37,wood=0x804325,gold=0xe7b270;
    const pieces=this.courtyard=[];
    const place=(wide,portrait,yaw,shade)=>{
      const node=group(...wide,yaw);
      node.userData.courtyard=true;
      const anchor=([x,z])=>new THREE.Vector3(x,this.groundAt(x,z),z);
      pieces.push({node,yaw,wide:anchor(wide),portrait:anchor(portrait),shade});
      return node;
    };
    const friend=place([-4.65,-1.83],[-3.23,-5.77],.36,[.94,.89,.61]);
    friend.name='courtyard-snowman';
    for(const [y,r] of [[.38,.56],[1.06,.434],[1.63,.351]]){
      part(friend,'ball',snow,0,y,0,r,r*.986,r);
    }
    for(const s of [-1,1]){
      part(friend,'ball',coal,s*.126,1.71,.317,.038,.045,.038);
      part(friend,'ball',0xd57868,s*.209,1.60,.273,.054,.029,.026);
      const end=[s*.825,1.31+(s<0?.13:0),.08];
      line(friend,wood,[s*.285,1.05,0],end,.038);
      line(friend,wood,end,[s*.99,end[1]+.06,.106],.021);
      line(friend,wood,end,[s*.86,end[1]+.17,.08],.02);
    }
    for(let i=-2;i<=2;i++)part(friend,'ball',coal,i*.055,1.488+i*i*.009,.316-i*i*.004,.018,.018,.018);
    for(const y of [.82,1.02,1.22])part(friend,'ball',coal,0,y,Math.sqrt(.434**2-(y-1.06)**2),.042,.042,.042);
    part(friend,'tip',0xff7e20,0,1.618,.45,.064,.29,.064).rotation.x=1.61;
    part(friend,'pole',red,0,1.374,0,.359,.144,.359);
    part(friend,'box',red,.20,1.159,.38,.154,.443,.069).rotation.z=.19;
    for(let i=0;i<2;i++)part(friend,'box',gold,.23,1.002+i*.077,.419,.152,.029,.019).rotation.z=.19;
    for(const [y,r,h,c] of [[1.899,.433,.069,coal],[2.062,.287,.335,coal],[1.976,.299,.081,red]]){
      part(friend,'pole',c,0,y,0,r,h,r);
    }
    part(friend,'ball',snow,0,2.221,0,.315,.081,.32);

    const bench=place([5.40,-2.13],[2.96,-4.70],-.46,[1.83,.83,.44]);
    bench.name='park-bench';
    for(const side of [-1,1]){
      const x=side*.87;
      for(const s of [-1,1])line(bench,coal,[x,-.22,s*.31],[x,.51,s*.235],.052);
      line(bench,coal,[x,.40,-.225],[x,1.18,-.373],.044);
      line(bench,coal,[x,.465,.21],[x,.733,.169],.039);
      line(bench,coal,[x,.733,.169],[x,.733,-.28],.041);
    }
    for(let j=0;j<3;j++){
      part(bench,'box',wood,0,.492,-.19+j*.19,2.18,.095,.174);
      part(bench,'box',wood,0,.673+j*.189,-.243-.04*j,2.18,.153,.072).rotation.x=-.2;
    }
    part(bench,'box',snow,0,1.164,-.331,2.21,.088,.12);
    part(bench,'box',snow,0,.581,0,2.18,.082,.56);
    const sled=place([4.31,-.57],[2.42,-1.98],-.49,[1.01,.54,.54]);
    sled.name='red-sled';
    for(const s of [-1,1]){
      const z=s*.25;
      line(sled,red,[-.585,.082,z],[.595,.082,z],.042);
      for(const x of [-.34,.39])line(sled,red,[x,.073,z],[x,.40,z],.044);
      const arc=[[-.585,.082],[-.709,.147],[-.756,.284],[-.70,.397],[-.57,.438]];
      for(let j=1;j<arc.length;j++)line(sled,red,[...arc[j-1],z],[...arc[j],z],.041);
    }
    line(sled,red,[-.57,.438,-.25],[-.57,.438,.25],.038);
    for(let j=0;j<4;j++)part(sled,'box',gold,.04,.406,(j-1.5)*.151,1.088,.074,.131);
    for(const {node} of pieces)this.batchStaticMeshes([...node.children],node);
    // Keep the moving skins out of the static village batches. Bench and sled
    // carry their passengers through all responsive placement changes.
    const material=new THREE.MeshStandardMaterial({vertexColors:true,roughness:.88});
    // A soft wool edge in moonlight, tinted by the actual coat colour.
    material.onBeforeCompile=shader=>{
      shader.fragmentShader=shader.fragmentShader.replace('#include <opaque_fragment>',`
        float fuzz=pow(1.0-clamp(dot(normal,normalize(vViewPosition)),0.0,1.0),3.0);
        outgoingLight+=diffuseColor.rgb*(vec3(.039,.041,.056)+fuzz*vec3(.16,.21,.29));
        #include <opaque_fragment>`);
    };
    const visitor=makeMoomin(material,false),sitter=makeMoomin(material,true),rider=makeTeetyWoo(material);
    const beside=place([-5.98,-1.29],[-2.37,-2.24],.77,[.67,.61,.54]);
    beside.name='snowman-visitor';
    visitor.mesh.position.y=-.026;
    beside.add(visitor.mesh);
    sitter.mesh.position.set(.24,.622-.20*.80,.138);
    sitter.mesh.rotation.y=-.14;
    bench.add(sitter.mesh);
    rider.mesh.position.set(.047,.448,0);
    rider.mesh.rotation.y=-.16;
    sled.add(rider.mesh);
    const coat=new THREE.MeshStandardMaterial({vertexColors:true,roughness:.83});
    material.userData.shellLit=coat.userData.shellLit=true;
    const fiberNoise=this.skyUniforms.noiseMap;
    coat.onBeforeCompile=shader=>{
      shader.uniforms.fiberNoise=fiberNoise;
      // Rest-space fibres stay fixed to the skin as the ears and head turn.
      shader.vertexShader='varying vec3 restPoint;\n'+shader.vertexShader.replace(
        '#include <begin_vertex>','#include <begin_vertex>\nrestPoint=position;');
      shader.fragmentShader='varying vec3 restPoint; uniform sampler2D fiberNoise;\n'+shader.fragmentShader
        .replace('#include <opaque_fragment>',`
          float facing=clamp(dot(normal,normalize(vViewPosition)),0.0,1.0);
          float rim=pow(1.0-facing,2.4);
          float fur=smoothstep(.02,.13,diffuseColor.g+diffuseColor.r*.47);
          float detail=1.0-smoothstep(.002,.011,length(fwidth(restPoint)));
          vec2 uvF=vec2(restPoint.x+.47*restPoint.z,restPoint.y-.38*restPoint.z);
          uvF.x+=.028*sin(uvF.y*15.0+uvF.x*5.0)+.009*sin(31.0*restPoint.z);
          float strand=texture2D(fiberNoise,uvF*vec2(1.94,.39)).r-.5;
          float fluff=texture2D(fiberNoise,uvF*vec2(.86,.2)).r-.5;
          outgoingLight+=diffuseColor.rgb*vec3(.061,.053,.05);
          outgoingLight+=fur*rim*(vec3(.19,.21,.27)+diffuseColor.rgb*.24);
          outgoingLight*=1.0+fur*detail*(strand*.28+fluff*.17);
          outgoingLight+=max(diffuseColor.g-.93,0.0)*vec3(3.0,3.8,4.0);
          #include <opaque_fragment>`);
    };
    this.animals=[makeWoodlandGuest(coat,true),makeWoodlandGuest(coat,false)];
    const fox=place([6.94,-.66],[2.54,.87],-.77,[.66,.52,.62]);
    const hare=place([-7.01,-.29],[-2.59,.77],.67,[.44,.45,.6]);
    fox.add(this.animals[0].mesh);
    hare.add(this.animals[1].mesh);
    this.guests=[visitor,sitter,rider];
    this.runner=makeSledRunner(visitor);
    this.runner.mesh.name='moomin-pulling-sled';
    this.runner.mesh.visible=false;
    this.runner.mesh.userData.courtyard=true;
    this.runner.mesh.renderOrder=-3;
    this.scene.add(this.runner.mesh);
    this.sled=sled;
    this.reins=makeReins();
    sled.add(this.reins);
    this.trailPoint=new THREE.Vector3();
    this.gripPoint=new THREE.Vector3();
    this.leadPoint=new THREE.Vector3();
    this.lastSkid=new THREE.Vector3();
    this.sledBank=0;

    for(const guest of this.guests)guest.mesh.renderOrder=-3;
    this.teaSteam=makeTeaSteam(sitter);
  }
  poseAnimalLegs(g,cycle,run,hop,jump,time){
    const {mesh,fox}=g,node=mesh.parent,angle=node.rotation.y;
    const a=Math.sin(angle),b=Math.cos(angle),scale=mesh.scale.x;
    const stride=fox?1.31:1.16;
    const wave=cycle*Math.PI*2;
    for(const leg of g.legs){
      const {top,bend,ankle,paw,thigh,shin,heel,side,rear}=leg;
      // Front feet receive the landing. The hind pair gathers under the belly,
      // then pushes off together in a hare and a fraction apart in a fox.
      const lag=rear?(fox?.355:.305):0;
      const lead=side>0?(fox?.092:rear?.009:.04):0;
      const phase=(cycle+1-lag-lead)%1;
      const stance=fox?.246:rear?.238:.205;
      const airborne=clamp((phase-stance)/(1-stance),0,1);
      const arc=4*airborne*(1-airborne);
      const planted=phase<stance&&jump<.012&&run>.55;
      const sweep=phase<stance?stance*.5-phase:
        stance*(smoothstep(0,1,airborne)-.5)+(1-stance)*airborne*(1-airborne)*(2*airborne-1);
      const fold=arc*arc;
      const extend=rear?gesture(phase,stance,.43,.514,.773):gesture(phase,.56,.78,.845,1);
      const restZ=rear?(fox?-.077:-.077):(fox?.226:.168);
      const center=rear?(fox?-.154:-.125):(fox?.196:.156);
      const reachZ=rear?(fox?-.192:-.23):(fox?.135:.114);
      // After landing, fold the front paws towards the chest clear of the advancing hocks.
      const gather=rear||fox?0:gesture(phase,.208,.352,.506,.715);
      const forward=center+stride*sweep+reachZ*extend+jump*(rear?-.092:.06)+.156*gather;
      // Pivot around the toe joint at push-off so the toes stay planted as the wrist rises.
      const fore=!fox&&!rear;
      const pad=fore?-leg.toes.position.y:0;
      const roll=fore?.48*run*(1-jump)*gesture(phase,.12,.233,.245,.385):0;
      const z=THREE.MathUtils.lerp(restZ,forward,run)+(roll?pad*(1-Math.cos(roll)):0);
      // Keep the planted front pair close together. The hind feet pass outside
      // them during the gather, then return under the hips in extension.
      const spread=fox?(rear?.051-.033*run:.012+.022*run*fold):
        rear?.017+.024*smoothstep(0,.38,run)+run*(
          .013*smoothstep(.22,1.45,Math.abs(g.bank))-.058*gesture(phase,.25,.48,.60,.78)):
        .012+run*(-.05+.069*gesture(phase,.335,.54,.73,.975));
      const x=leg.x+side*spread;
      const reach=run*(rear?.037:.029)*Math.cos(2*Math.PI*phase);
      let base=top.position;
      if(fox){
        const height=rear?.443:.423;
        const anchorY=THREE.MathUtils.lerp(leg.y,height+.024*Math.cos(wave+(rear?2:0)),run);
        const anchorZ=THREE.MathUtils.lerp(rear?leg.z:.174,center,run)+reach+(rear?-.041:.045)*extend*run;
        base.set(x,anchorY-.018*side*run*g.bank,anchorZ);
      }else{
        const mount=top.parent,spine=g.body;
        // Solve in mesh space, including the sliding shoulder and rolling hips.
        top.position.set(x,leg.y-mount.rest.y+.44*reach,
          leg.z-mount.rest.z+.56*reach+run*(rear?.004:.015+.017*gather));
        base=leg.anchor.copy(top.position).applyQuaternion(mount.quaternion).add(mount.position)
          .applyQuaternion(spine.quaternion).add(spine.position);
        leg.counter.multiplyQuaternions(spine.quaternion,mount.quaternion).invert();
      }
      const px=node.position.x+scale*(b*base.x+a*z),pz=node.position.z+scale*(-a*base.x+b*z);
      const ground=this.groundAt(px,pz);
      const rise=run*(fold*(rear?.169:.096)+.058*gather)*(1-jump)+jump*.084+(roll?pad*Math.sin(roll):0);
      const terrain=clamp((ground-node.position.y)/scale,-.108,.12);
      const y=.039+rise+terrain*(1-hop*3)*(1-jump);
      // Solve in the sagittal plane, with opposite flexion at knee and elbow.
      // Couple the hare's wrist to the forearm. Solve the two segments as a
      // single link to the paw pad, then recover the forearm angle from its offset.
      const curl=fore?run*(1-jump)*gesture(phase,stance,.39,.55,.79):0;
      const wrist=-.12+.72*curl;
      const along=fore?shin+heel*Math.cos(wrist):shin,across=fore?heel*Math.sin(wrist):0;
      const link=fore?Math.hypot(along,across):shin;
      let heelPitch=rear?-.74+run*(.16-1.48*sweep-.43*fold+(fox?1.22:1.61)*extend)+.32*jump:
        -.16+run*(-.96*sweep+.62*fold)+.24*jump;
      const dy=Math.max(.025,base.y-y-(fore?0:heel*Math.cos(heelPitch)));
      const dz=z-base.z+(fore?0:heel*Math.sin(heelPitch));
      const d=clamp(Math.hypot(dy,dz),Math.abs(thigh-link)+.001,thigh+link-.001);
      const line=Math.atan2(-dz,dy),sign=rear?-1:1;
      const upper=line+sign*Math.acos(clamp((d*d+thigh*thigh-link*link)/(2*d*thigh),-1,1));
      const lower=line-sign*Math.acos(clamp((d*d+link*link-thigh*thigh)/(2*d*link),-1,1))
        -(fore?Math.atan2(across,along):0);
      if(fore)heelPitch=lower+wrist;
      top.rotation.set(upper,0,0);
      if(!fox){
        top.quaternion.premultiply(leg.counter);
        if(rear)leg.haunch.scale.set(1-.24*run,1,1-.32*run);
        leg.rolls[0].rotation.x=.5*(lower-upper);
        leg.rolls[1].rotation.x=.5*(heelPitch-lower);
        if(rear){
          const lift=gesture(phase,stance-.03,stance+.04,stance+.12,stance+.29);
          leg.toes.rotation.x=run*(-.38*lift+.21*extend);
        }
      }
      bend.rotation.x=lower-upper;
      ankle.rotation.x=heelPitch-lower;
      if(fore){
        // Roll off the pad, follow the wrist in flight, then flatten before touchdown.
        const lift=Math.max(run*gesture(phase,.237,.385,.84,.99),jump);
        const pitch=clamp(heelPitch+Math.PI*.5+.32*curl-.11*extend,.07,1.34);
        paw.rotation.x=roll+pitch*lift-Math.PI*.5-heelPitch;
        leg.toes.rotation.x=-roll+lift*(.12*curl-.08*extend);
      }else{
        const toe=run*(arc*(.54-.92*airborne)+extend*(rear?(fox?1.32:2.08):-.07))+jump*(rear?.25:-.14);
        paw.rotation.x=toe-heelPitch+.48*gather*run;
      }
      if(planted&&!leg.planted){
        const toeZ=(fore?pad*Math.cos(roll):leg.length*.42)*scale;
        this.snowTracks.paw(px+a*toeZ,pz+b*toeZ,angle,fox);
        if(rear)this.kickPowder(px,pz,fox?3:5,time);
      }
      leg.planted=planted;
    }
  }

  runAnimal(g,travel,t,time,startle){
    const {fox,body,head,tail,mesh,running:run}=g;
    const cycle=(travel/((fox?1.31:1.16)*mesh.scale.x))%1,wave=cycle*2*Math.PI;
    const vault=fox?0:clamp((t+.055)/.72,0,1);
    const jump=4*vault*(1-vault);
    const launch=fox?.696:.554;
    const flight=clamp((cycle-launch)/(1-launch),0,1);
    const air=4*flight*(1-flight);
    const hop=run*(fox?.105:.171)*air*(1-jump)+.565*jump;
    const land=gesture(cycle,0,.088,.14,.302);
    const push=gesture(cycle,.33,.442,.512,.64);
    const rise=run*(.021*push-.047*land);
    const pitch=run*(fox?1.02-.11*Math.sin(wave-1.6)+.12*land:
      .737-.085*Math.sin(wave-1.6)+.035*land)+jump*(vault-.5)*.8;
    const pivot=body.rest.y;
    mesh.position.y=hop;
    mesh.scale.y=mesh.scale.x*(1+.012*Math.sin(3*time)*(1-run));
    body.position.y=pivot+run*((fox?.452:.329)-pivot)+rise-.032*startle;
    body.rotation.set(pitch,0,-g.bank*.13,'ZXY');
    const glance=fox?gesture(t,1.05,1.51,1.91,2.38):gesture(t,.86,1.31,1.7,2.18);
    head.rotation.order='XYZ';
    head.rotation.x+=-pitch+run*(.053*Math.sin(wave-.55)-.06)+.097*land*run;
    const look=run*(g.look||0);
    head.rotation.y+=.083*g.bank+.61*run*glance+.67*look;
    for(const {pupil} of g.eyes)pupil.position.x+=.012*look;
    head.rotation.z+=.11*glance+.087*g.bank;
    if(fox){
      tail.position.set(.06*(1-run),.14+run*.302+rise,-.18-.105*run);
      for(let i=0;i<4;i++){
        const link=g.brush[i],sway=Math.sin(time*1.72-.47*i);
        const idle=-(i===0?.97:i===1?1.21:i===2?.94:.54)+sway*.046;
        const trail=.094*Math.sin(wave-.73*i)-(.06+.044*i)*g.bank;
        link.rotation.set(THREE.MathUtils.lerp(.09, .084+.086*Math.cos(wave-.64*i),run),
          THREE.MathUtils.lerp(idle,trail,run),.02*sway,'YXZ');
      }
    }else{
      const {pelvis,chest,neck,tips}=g.rig;
      const tuck=gesture(cycle,.07,.217,.34,.51);
      const stretch=gesture(cycle,.51,.73,.836,1);
      const arch=run*(.126*tuck-.105*stretch-.088*jump);
      const breath=.011*Math.sin(time*2.78)*(1-run);
      pelvis.rotation.set(-arch,.066*g.bank,.042*run*Math.sin(wave));
      // In flight the pelvis trails the ribs and the lumbar line flattens.
      const lengthen=run*(.73+.27*stretch);
      pelvis.position.y=-.021-.049*lengthen;
      pelvis.position.z=-.092+.016*run*(tuck-stretch)+.012*run;
      g.rig.flank.scale.set(1-.245*run,1-.13*run,1-.35*run);
      g.rig.waist.scale.set(1-.17*run,1,1-.245*run);
      chest.rotation.set(arch+breath,-.057*g.bank,-.045*run*Math.sin(wave));
      chest.position.y=.066+run*(.018+.016*stretch-.013*land);
      neck.rotation.x=-.26*pitch-.53*arch+.024*Math.sin(time*2.8);
      head.rotation.x-=neck.rotation.x+chest.rotation.x;
      tail.position.set(0,-.035-.066*run,-.153+.018*run);
      tail.scale.setScalar(1-.21*run);
      tail.rotation.x=.18*run*Math.sin(wave-.71)-.09*land*run;
      for(let j=0;j<2;j++){
        const delay=wave-.83-.34*j;
        tips[j].rotation.x=-.095+.18*run*Math.sin(delay)-.14*jump+.08*Math.sin(2.83*time+.8*j);
        tips[j].rotation.z=(j?1:-1)*(.054+.07*Math.sin(2.1*time+j))-.071*g.bank;
      }
    }
    for(let j=0;j<2;j++){
      const twitch=j?g.ears[j].rotation.x:0;
      const lag=wave-.6-j*.45;
      g.ears[j].rotation.x=(1-run)*twitch-run*((fox?.36:.85)+.15*Math.sin(lag))
        +startle*.19+.14*run*land+.09*jump;
      g.ears[j].rotation.z+=.22*look-.045*g.bank;
    }
    this.poseAnimalLegs(g,cycle,run,hop,jump,time);
    return hop;
  }
  playCourtyard(m,time,show){
    const small=this.courtyardPortrait,t=m.chase;
    if(this.crossingX!==m.hitX||this.smallTracks!==small){
      this.crossingX=m.hitX;
      this.smallTracks=small;
      this.trails=chaseTracks(m.hitX,small);
      const x=small?2.42:4.31,z=small?-1.98:-.57;
      this.arrival=trail([[0,15,2],[2,9.3,1.92],[3.25,6.52,small?-1.26:.79],
        [4.36,x+1.27,z-.14],[5.6,x,z]]);
      this.departure=trail([[0,x,z],[1.4,x-.27,z+1.35],[2.65,small?2.74:3.37,2.96],
        [3.84,1.34,4.76],[5.25,-2.16,4.99],[7.43,-8,3.52],[10,-15,2.41]]);
      this.fetch=trail([[0,15,2.5],[1.9,8.93,2.14],[3.28,5.67,1.33],[4.35,x+.28,z+1.39],
        [5,x-.19,z+1.08]]);
    }
    const p=this.trailPoint,shadows=this.visitorShadows.value;
    shadows[4].w=0;
    for(let i=0;i<2;i++){
      const g=this.animals[i],keys=this.trails[i],first=keys[0].t,last=keys[keys.length-1].t;
      const fox=g.fox,node=g.mesh.parent;
      const wasRunning=g.running;
      const run=g.running=gesture(t,first,first+.57,last-.63,last);
      // Average the incoming and outgoing bearings over a short stride.
      let direction=sampleTrail(keys,t,p);
      const yaw=fox?-.77:.67;
      let lead=0;
      if(run){
        const q=this.leadPoint;
        sampleTrail(keys,t-.23,q);
        const incoming=Math.atan2(p.x-q.x,p.z-q.z);
        sampleTrail(keys,t+.23,q);
        const outgoing=Math.atan2(q.x-p.x,q.z-p.z);
        direction=turnTo(incoming,outgoing,.5);
        lead=clamp(turnTo(direction,outgoing,1)-direction,-.42,.42);
      }
      const startle=gesture(t,first-1,first-.37,first,first+.4);
      const angle=turnTo(yaw,direction,gesture(t,first-.35,first+.28,last-.31,last+.45));
      const travel=strideDistance(g,node.position,p,run);
      const yawRate=turnTo(node.rotation.y,angle,1)-node.rotation.y;
      const dt=clamp(time-(g.lastTime??time),0,.08);
      g.lastTime=time;
      const bank=clamp(yawRate/Math.max(.005,dt),-2,2);
      const follow=1-Math.exp(-dt*9);
      g.lean=run?THREE.MathUtils.lerp(g.lean||0,bank,follow):0;
      g.bank=run*g.lean;
      g.look=run?THREE.MathUtils.lerp(g.look||0,lead,1-Math.exp(-dt*16)):0;
      node.rotation.y=angle;
      node.position.x=p.x;node.position.z=p.z;
      g.head.rotation.y=THREE.MathUtils.lerp(g.head.rotation.y,fox?-.26:.57,startle);
      g.head.rotation.y=THREE.MathUtils.lerp(g.head.rotation.y,.09*Math.sin(t*4),run);
      if(run||wasRunning)node.position.y=this.groundAt(p.x,p.z)-.005;
      const hop=this.runAnimal(g,travel,t,time,startle);
      shadows[i].set(p.x,p.z,fox?1.57:2.05,.44/(1+hop*3));
    }
    this.guests[0].head.rotation.y+=.36*gesture(t,-3,-1.9,1,2.3);
    this.guests[0].head.rotation.x+=.23*gesture(t,-3,-1.4,1.1,2.1);
    this.storyZoom=1.28*gesture(t,-3,-.85,2.28,4.5);
    const sitter=this.guests[1],look=gesture(t,-.6,.47,1.86,3.8);
    const cupUp=sitter.cupUp;
    sitter.head.rotation.y-=.45*look*(1-cupUp);
    sitter.head.rotation.x+=.21*look*(1-cupUp);
    this.playSled(m,time,show);
  }

  playSled(m,time,show){
    const sled=this.sled,rider=this.guests[2],runner=this.runner,small=this.courtyardPortrait;
    // On short paths the next pass is also the next arrival.
    const gap=m.cycleDuration-m.impact-9.16,repeat=gap>24;
    const age=m.chase-9.16,returning=repeat&&age>=18;
    const lap=returning?age-18:repeat&&m.passIndex>0?6:m.chase+m.impact;
    const visit=returning?-1:age*Math.max(1,17.35/gap);
    const drive=visit-6.74;
    const incoming=lap<5.6;
    const p=this.trailPoint,grip=this.gripPoint;
    let yaw=small?1.52:1.04;
    if(incoming){
      const theta=sampleTrail(this.arrival,lap,p);
      yaw=turnTo(theta+Math.PI/2,yaw,smoothstep(3.92,5.6,lap));
    }else{
      const theta=sampleTrail(this.departure,drive,p);
      yaw=turnTo(yaw,theta+Math.PI/2,smoothstep(-1.14,.86,drive));
    }
    const moving=incoming?1-smoothstep(4,5.6,lap):gesture(drive,0,1.34,8.33,10);
    const gripMix=smoothstep(5.23,5.48,visit),tension=smoothstep(5.56,6.87,visit);
    const reach=gesture(visit,4.68,5.45,5.67,6.65);
    const come=gesture(visit,0,.62,4.11,5.04);
    this.rideClose=gesture(visit,3,4.62,13,15);
    this.storyZoom+=1.75*gesture(drive,1,3.15,6.85,8.63);
    sled.visible=drive<9.91;
    runner.mesh.visible=visit>0&&drive<9.3;
    const shadows=this.visitorShadows.value;
    shadows[2].w=shadows[3].w=0;
    if(this.tracking&&this.guestFocus===rider&&(drive>6||lap<2.1)){
      this.options.onGuest(false);
    }
    if(!sled.visible)return;
    shadows[2].set(p.x,p.z,1.19,.4);
    const c=Math.cos(yaw),s=Math.sin(yaw);
    const front=this.groundAt(p.x-.51*c,p.z+.51*s),rear=this.groundAt(p.x+.51*c,p.z-.51*s);
    const left=this.groundAt(p.x-.25*s,p.z-.25*c),right=this.groundAt(p.x+.25*s,p.z+.25*c);
    const lead=sampleTrail(this.departure,drive+.36,this.leadPoint)+Math.PI/2;
    const turn=incoming?0:clamp(turnTo(yaw,lead,1)-yaw,-.39,.39)*moving;
    const bank=clamp(Math.atan2(left-right,.5),-.18,.18);
    this.sledBank+=(bank-this.sledBank)*(1-Math.exp(-14*clamp(time-(this.sledTime??0),0,.1)));
    this.sledTime=time;
    const tilt=clamp(Math.atan2(rear-front,1.02),-.22,.22);
    sled.position.set(p.x,Math.max((front+rear)*.5,(left+right)*.5-.013)-.036,p.z);
    sled.rotation.set(this.sledBank+.012*moving*Math.sin(time*6),yaw,tilt,'YXZ');
    const prev=this.lastSkid;
    const length=Math.hypot(p.x-prev.x,p.z-prev.z);
    if(moving&&length>.046&&length<.72){
      const samples=Math.ceil(length/.075),delta=turnTo(prev.y,yaw,1)-prev.y;
      for(let j=1;j<=samples;j++){
        const w=j/samples,angle=prev.y+w*delta;
        const x=prev.x+w*(p.x-prev.x),z=prev.z+w*(p.z-prev.z);
        for(let side=-1;side<=1;side+=2){
          this.snowTracks.stamp(x+side*.25*Math.sin(angle),z+side*.25*Math.cos(angle),
            .084,.041,angle,208);
        }
      }
    }
    if(!moving||length>.046)prev.set(p.x,yaw,p.z);
    rider.mesh.rotation.y=-.68*yaw-.19-.49*gesture(visit,3,4.75,6.5,8.5);
    const brake=incoming?gesture(lap,3.8,4.71,4.97,5.6):0;
    const tug=gesture(visit,6.48,6.79,6.91,7.44);
    rider.body.rotation.x+=moving*(.079+.039*Math.sin(time*9.4))+.21*brake-.17*tug;
    rider.body.rotation.z=.51*turn-.54*this.sledBank;
    rider.head.rotation.z-=.36*turn+.065*moving*Math.sin(time*6.8);
    rider.head.rotation.x+=.12*brake-.12*tug;
    rider.arms[0].rotation.z=.34*moving+.68*Math.abs(turn);
    rider.arms[1].rotation.z=-.28*moving-.58*Math.abs(turn);
    rider.head.rotation.y-=.34*gesture(visit,2.6,3.8,5.25,6.6);
    rider.arms[1].rotation.x-=gesture(visit,2.75,3.41,4.66,5.24)*(1.6+.24*Math.sin(time*12));
    rider.tail.rotation.y+=.37*moving*Math.sin(time*7);
    grip.set(-1.145,.261,-.385);
    if(runner.mesh.visible){
      const tow=1.55+.21*tension,side=.095+.295*tension;
      // The runner starts the bend first, with the sled trailing the hand.
      const towAngle=yaw+.51*turn;
      const a=Math.cos(towAngle),b=Math.sin(towAngle);
      const x=p.x-tow*a-side*b,z=p.z+tow*b-side*a;
      const angle=sampleTrail(this.fetch,visit,p),arrive=smoothstep(3.71,5,visit);
      p.x+=(x-p.x)*arrive;p.z+=(z-p.z)*arrive;
      const pace=come+gesture(drive,-.25,.62,8.33,10);
      const mesh=runner.mesh,scale=mesh.scale.x;
      const travel=strideDistance(runner,mesh.position,p,pace);
      const reset=visit<(runner.lastVisit??0)||visit-(runner.lastVisit??0)>.16;
      runner.lastVisit=visit;
      const stride=1.27,cycle=travel/(scale*stride),step=cycle*2*Math.PI;
      const leg=Math.sin(step)*pace,beat=Math.cos(step*2);
      // Turn towards a fixed grip bearing first. Interpolating a moving bearing
      // across the +/- pi boundary would flip the whole skeleton in one frame.
      const approach=smoothstep(3.77,5.04,visit),depart=smoothstep(5.52,6.69,visit);
      const facing=turnTo(angle,towAngle-Math.PI/2+2.56,approach)-2.56*depart;
      const pivot=approach+depart;
      const glance=gesture(drive,.68,1.35,1.87,2.54);
      const focus=gesture(visit,3.72,4.4,5.6,6.43);
      const check=gesture(drive,.42,1.03,1.76,2.26);
      const floor=this.groundAt(p.x,p.z);
      const bounce=pace*(.034*beat+.028);
      const ca=Math.cos(facing),sa=Math.sin(facing);
      shadows[3].set(p.x,p.z,1.54,.48-1.6*bounce);
      mesh.rotation.y=facing;
      mesh.position.set(p.x,floor+scale*bounce-.112*reach,p.z);
      runner.aimX=.016*check+.011*turn-.008*focus;
      runner.aimY=-.017*focus+.005*check-.004*tug;
      runner.attention=focus+check;
      runner.effort=tension*pace;
      runner.flinch=Math.max(gesture(visit,4.61,4.68,4.72,4.82),gesture(visit,6.5,6.58,6.63,6.76));
      animateMoomin(runner,time+5.33,0);
      runner.body.rotation.set(.52*reach+.18*moving+.13*come+.055*tug,
        -.102*leg+.11*tension,.05*leg-.36*turn);
      runner.head.rotation.x+=.16*reach-.109*moving+.045*pace*Math.sin(2*step-.4)-.065*glance;
      runner.head.rotation.y=.56*glance+.087*leg+.42*turn-.18*focus;
      runner.head.rotation.z=.19*turn-.046*leg+.052*glance;
      runner.tail.rotation.y=-.83+.28*pace*Math.sin(step-.75)-.33*turn;
      runner.tail.rotation.z+=.13*pace*Math.sin(step-1.15);
      for(let i=0;i<2;i++){
        const sign=i?1:-1,arm=runner.arms[i],hand=i?runner.freePaw:runner.wrist;
        const pull=i?gripMix:0;
        // The pad travels backward at ground speed in stance, then swings through.
        const foot=runner.feet[i],phase=(cycle+.5*i)%1,stance=.38;
        const u=clamp((phase-stance)/(1-stance),0,1),arc=4*u*(1-u);
        const travelZ=stride*(stance*.5-phase+smoothstep(0,1,u))*pace;
        const pitch=arc*arc*pace*(.58-.88*u);
        const pivotStep=Math.max(0,sign*Math.sin(pivot*4*Math.PI));
        const lateral=sign*.21*scale,along=(travelZ+.108)*scale;
        const x=p.x+lateral*ca+along*sa,z=p.z-lateral*sa+along*ca;
        // Hold the pad in world space through stance and release it during toe-off.
        const lift=Math.max(arc*arc*pace,pivotStep);
        const hold=1-smoothstep(.07,.58,lift);
        const pin=foot.anchor;
        if(reset||!hold||!foot.locked)pin.set(x,facing,z);
        foot.locked=hold>0&&(foot.locked||lift<.075);
        const dx=pin.x-x,dz=pin.z-z;
        const weight=hold*Math.min(1,.16*scale/Math.max(.001,Math.hypot(dx,dz)));
        const fx=x+weight*dx,fz=z+weight*dz;
        const surface=clamp((this.groundAt(fx,fz)-floor)/scale,-.082,.088);
        const twist=clamp(turnTo(facing,pin.y,1)-facing,-.52,.52)*hold;
        const roll=pitch+.135*pivotStep;
        const footZ=.108*Math.cos(roll)-.394*Math.sin(roll);
        const st=Math.sin(twist),ct=Math.cos(twist);
        foot.rotation.set(roll,twist,0);
        foot.position.x=foot.rest.x+weight*(dx*ca-dz*sa)/scale+sign*.03*(1-ct)-footZ*st;
        foot.position.z=foot.rest.z+travelZ+weight*(dx*sa+dz*ca)/scale+.108-footZ*ct+sign*.03*st;
        foot.position.y=foot.rest.y+.154*arc*arc*pace+.073*pivotStep-bounce+.112*reach/scale
          +surface*(1-lift)+.394*(Math.cos(roll)-1)+.108*Math.sin(roll);
        const planted=lift<.02&&(pace>.52||pivotStep>0);
        if(planted&&!foot.planted&&!reset){
          this.snowTracks.stamp(fx,fz,.113,.184,facing+twist,203);
          this.kickPowder(fx,fz,3,time);
        }
        foot.planted=planted;
        const swing=sign*pace*Math.cos(step+.38);
        const follow=sign*pace*Math.cos(step-.06);
        arm.rotation.set(-.73*swing*(1-pull)+.07*pull*leg,pull*1.14,-sign*(1.04-.33*pull+.08*pace));
        hand.parent.rotation.set(.16-.95*pull-.44*follow*(1-pull),0,-sign*(1.82-.34*pull-.15*swing));
        hand.rotation.set(.14+.126*follow*(1-pull),sign*.77,-sign*(.17+.083*follow));
        runner.ears[i].rotation.x=.075*pace*Math.cos(2*step-.76-i*.29)+.16*reach;
        for(let j=0;j<4;j++){
          const close=smoothstep(5.11+j*.027,5.39+j*.027,visit);
          runner.fingers[i*5+j].rotation.x=.24+.055*(3-j)+.064*follow+(i?.88*close:0);
        }
      }
      runner.fingers[4].rotation.set(.08,-.28,.26);
      runner.fingers[9].rotation.set(.08,.27-.53*gripMix,-.23);
      // Bend first, close the paw on the loop, then put the runner's weight into the turn.
      if(reach&&this.motionFrame){
        const hand=runner.freePaw,f=this.motionFrame;
        const contact=gesture(visit,4.85,5.25,5.54,6.11);
        const target=f.gazeWork.copy(grip);
        sled.localToWorld(target);
        hand.getWorldQuaternion(f.gazeQ);
        target.sub(p.set(0,.086,.02).applyQuaternion(f.gazeQ).multiplyScalar(mesh.scale.x));
        hand.getWorldPosition(p).lerp(target,contact);
        f.gazeAhead.set(Math.cos(facing),-.42,-Math.sin(facing));
        this.solveRiggedLimb(runner.arms[1],hand.parent,hand,p,f.gazeAhead);
        hand.parent.getWorldQuaternion(f.parentQ).invert();
        hand.quaternion.copy(f.parentQ.multiply(f.gazeQ));
      }
      if(gripMix){
        p.set(0,.086,.02);
        runner.freePaw.localToWorld(p);
        sled.worldToLocal(p);
        grip.lerp(p,gripMix);
      }
    }
    if(gripMix||this.hadGrip!==false){
      const taut=tension*smoothstep(.64,.86,-grip.x-.61);
      bendReins(this.reins,grip,taut,gripMix*(.055*turn+.012*moving*Math.sin(8*time)));
    }
    this.hadGrip=gripMix>0;
    if(moving>.18&&time-(this.lastDust??-1)>.108){
      const side=Math.sin(time*18)>0?1:-1;
      this.kickPowder(sled.position.x+.51*c+side*.25*s,sled.position.z-.51*s+side*.25*c,3,time);
    }
  }

  kickPowder(x,z,count,time){
    this.lastDust=time;
    const floor=this.groundAt(x,z),strength=count>8?1.95:.86;
    // Reserve the first 52 slots for shovel packets, even during the chase.
    for(let i=52;i<this.snowSprayParticles.length;i++){
      const f=this.snowSprayParticles[i];
      if(f.life>0)continue;
      const a=count*2.4+time;
      f.origin.set(x+.16*Math.cos(a),floor+.068,z+.17*Math.sin(a));
      f.v.set(Math.sin(a)*strength,(.55+.58*Math.random())*strength,Math.cos(a)*strength*.75);
      f.born=time;f.life=f.max=.64;f.chunk=false;f.mass=0;
      this.sprayActive=true;
      if(--count===0)break;
    }
  }

  playSlip(m,time){
    const t=m.chase;
    if(t<0||t>=recoveryTime)return;
    const root=this.slip,base=this.worker.position;
    const startle=gesture(t,0,.115,.22,.52);
    const sink=gesture(t,.105,.585,2.31,3.37);
    const rock=gesture(t,.48,.78,.9,1.66);
    const brace=gesture(t,1.27,2.28,2.57,3.45);
    const transfer=gesture(t,1.08,1.31,1.48,1.81)-gesture(t,1.67,1.89,2.25,2.86);
    const seated=gesture(t,.37,.59,1.85,2.63);
    const land=Math.max(0,t-.585);
    const bounce=Math.exp(-7*land)*Math.sin(17*land);
    const tilt=.94*gesture(t,.16,.69,1.16,2.47)+.09*startle;
    if(this.riggedMotion){
      const f=this.motionFrame,bones=this.riggedBones,tool=this.riggedShovel;
      const hips=bones.get('hips'),spine=bones.get('spine'),chest=bones.get('chest');
      const p=this.trailPoint,head=bones.get('head');
      // Keep the solved two-handed grip in chest space through the recoil.
      chest.updateWorldMatrix(true,false);
      f.matrix.copy(chest.matrixWorld).invert();
      const curl=.19*startle-.34*rock+.21*brace+.11*bounce;
      spine.rotateX(.55*curl);
      chest.rotateX(.45*curl);
      chest.rotateY(.14*startle-.13*seated+.09*brace+.083*transfer);
      spine.rotateZ(.055*transfer);
      chest.updateWorldMatrix(true,false);
      tool.applyMatrix4(f.matrix.premultiply(chest.matrixWorld));
      // Both arms swing about the line through the shoulders, carrying the shovel.
      const left=bones.get('upperarml'),right=bones.get('upperarmr');
      left.getWorldPosition(f.a);
      right.getWorldPosition(f.b);
      f.axis.subVectors(f.b,f.a).normalize();
      const raise=.19*startle+.105*seated+.255*brace+.11*gesture(t,.19,.4,.46,.74);
      f.delta.setFromAxisAngle(f.axis,raise);
      tool.position.sub(f.a).applyQuaternion(f.delta).add(f.a);
      tool.quaternion.premultiply(f.delta);
      for(let j=0;j<2;j++){
        const arm=j?right:left;
        arm.getWorldQuaternion(f.worldQ).premultiply(f.delta);
        arm.parent.getWorldQuaternion(f.parentQ).invert();
        arm.quaternion.copy(f.parentQ.multiply(f.worldQ));
      }
      const nod=gesture(t,.49,.665,.8,1.2);
      head.rotateX(.28*rock+.105*seated-.135*startle+.14*nod-.074*brace);
      head.rotateZ(.09*gesture(t,1.05,1.36,1.72,2.19)*Math.sin(11*t)-.044*transfer);
      head.rotateX(.092*gesture(t,1.5,1.88,2.07,2.53)-.073*gesture(t,2.25,2.56,2.74,3.25));
      const squint=gesture(t,.43,.55,.77,.96)+gesture(t,1.23,1.32,1.38,1.5);
      for(const eye of this.workerAppearance.eyes)eye.scale.y*=1+.17*startle-.91*squint;
      // Slide the pelvis down first. The shoulders continue back after contact.
      hips.getWorldPosition(p);
      const x=p.x+.055*startle-.206*sink+.116*brace;
      const z=p.z+.047*seated-.019*brace+.044*transfer;
      const y=THREE.MathUtils.lerp(p.y,this.groundAt(x,z)+.157,sink)+.036*bounce-.022*startle;
      root.rotation.z=tilt;
      root.position.set(x,y,z).sub(p.applyQuaternion(root.quaternion));
      this.visitorShadows.value[4].set(x,z,1.4,.61*seated);
      // The leading heel slips. Each boot then plants before the hips rise.
      for(let j=0;j<2;j++){
        const foot=this.feet[j],u=t-.096*j;
        const slide=gesture(u,.05,.47,1.13+.43*j,1.77+.43*j);
        const kick=gesture(u,.15,.46,.58,.97+.13*j);
        const step=gesture(u-.43*j,1.12,1.39,1.46,1.77);
        const tx=foot.target.x+(j?.264:.133)*slide;
        const tz=foot.target.z+(j?.047:-.029)*slide;
        const lift=(j?.099:.197)*kick+.052*step+.009*slide;
        // Stay aligned to uneven snow as the heel returns to its footprint.
        const ground=this.groundAt(tx,tz);
        const heel=this.groundAt(tx-.09,tz),toe=this.groundAt(tx+.09,tz);
        const ridge=Math.max(0,(heel+toe)*.5-ground);
        f.target.set(tx,ground+foot.soleHeight+lift+Math.min(.035,ridge)*sink,tz);
        f.groundQ.copy(root.quaternion).invert().multiply(foot.bone.getWorldQuaternion(f.q));
        f.kneeBend.set(1,1.32*sink,(j?.13:-.13)*sink);
        this.solveRiggedLimb(foot.upper,foot.lower,foot.bone,f.target,f.kneeBend);
        f.groundNormal.set(heel-toe,.18,this.groundAt(tx,tz-.09)-this.groundAt(tx,tz+.09)).normalize();
        f.worldQ.setFromUnitVectors(f.up,f.groundNormal);
        f.worldQ.multiply(f.q.setFromAxisAngle(f.up,foot.yaw)).multiply(foot.flatQ);
        f.worldQ.slerp(f.groundQ,1-sink);
        foot.bone.parent.getWorldQuaternion(f.parentQ).invert();
        foot.bone.quaternion.copy(f.parentQ.multiply(f.worldQ));
        foot.bone.rotateX(-.36*kick-.115*slide+.13*step);
        foot.bone.getWorldPosition(p);
        this.soleShadows.value[j].set(p.x,p.z,.47*(1-smoothstep(0,.1,lift)));
      }
    }else{
      root.rotation.z=tilt+.32*rock;
      root.position.copy(base).applyQuaternion(root.quaternion).negate().add(base);
      root.position.x+=.23*sink;
    }
    if(t>=.585&&t<.84&&this.impactLap!==m.passIndex){
      this.impactLap=m.passIndex;
      this.kickPowder(m.x-.15,m.z+.06,23,time);
      this.snowTracks.stamp(m.x-.19,m.z+.06,.39,.29,0,182);
      this.snowTracks.stamp(m.x-.49,m.z+.06,.23,.21,0,156);
    }
  }
  supportSnowGuest(dt){
    // Sample under each sole. Keep a shallow impression as the snow grows,
    // damping the half-second terrain updates to avoid stepping the camera.
    const g=this.guests[0],mesh=g.mesh,base=mesh.parent;
    const yaw=base.rotation.y+mesh.rotation.y,scale=mesh.scale.x;
    const a=Math.cos(yaw)*scale,b=Math.sin(yaw)*scale;
    const x=base.position.x+b*.113,z=base.position.z+a*.113;
    const left=this.groundAt(x-a*.201,z+b*.201);
    const right=this.groundAt(x+a*.201,z-b*.201);
    const target=(left+right)*.5-base.position.y-.008;
    const offset=clamp((right-left)*.5/scale,-.054,.054);
    const mix=this.motionPaused||this.staticPoseDirty?1:1-Math.exp(-dt*7);
    mesh.position.y+=(target-mesh.position.y)*mix;
    for(const animal of this.animals){
      if(animal.running)continue;
      const p=animal.mesh.parent.position;
      const angle=animal.mesh.parent.rotation.y;
      const front=this.groundAt(p.x+.19*Math.sin(angle),p.z+.19*Math.cos(angle));
      const level=Math.min(front,this.groundAt(p.x,p.z));
      p.y+=(level-.019-p.y)*mix;
    }
    for(let j=0;j<2;j++){
      const foot=g.feet[j];
      foot.position.y+=(foot.rest.y+(j?offset:-offset)-foot.position.y)*mix;
    }
  }
  layoutCourtyard(portrait) {
    if(this.courtyardPortrait===portrait)return;
    this.courtyardPortrait=portrait;
    for(const animal of this.animals)animal.mesh.scale.setScalar(portrait?.88:1);
    this.guests[0].mesh.rotation.y=portrait?-.42:0;
    this.guests[2].mesh.rotation.y=portrait?.15:-.16;
    const mask=this.snowOcclusion,colors=this.terrainColors,targets=this.terrainTargetColors;
    // Stamp only the affected grid cells on a change of orientation.
    const stamp=(x,z,yaw,[rx,rz,density])=>{
      const a=Math.cos(yaw),b=Math.sin(yaw),radius=Math.max(rx,rz);
      for(let row=Math.floor((33+z-radius)*4);row<=(33+z+radius)*4;row++){
        for(let col=Math.floor((29+x-radius)*4);col<=(29+x+radius)*4;col++){
          const i=row*233+col,dx=this.terrainXs[i]-x,dz=this.terrainZs[i]-z;
          mask[i]+=density*Math.max(0,1-((a*dx-b*dz)/rx)**2-((b*dx+a*dz)/rz)**2)**2;
        }
      }
    };
    const previous=mask.slice();
    mask.fill(0);
    for(const {node,yaw,wide,portrait:small,shade} of this.courtyard){
      const p=node.position.copy(portrait?small:wide);
      node.rotation.y=yaw;
      if(node===this.sled||node===this.animals[0].mesh.parent||node===this.animals[1].mesh.parent)continue;
      stamp(p.x,p.z,node.rotation.y,shade);
    }
    for(const x of [-9.2,9.2])stamp(x,.7,0,[.62,.62,.48]);
    for(let i=0;i<mask.length;i++){
      const delta=previous[i]-mask[i];
      if(!delta)continue;
      for(let channel=0;channel<3;channel++){
        const amount=delta*(channel===0?1:channel===1?.86:.69);
        colors[i*3+channel]+=amount;
        targets[i*3+channel]+=amount;
      }
    }
    this.uploadAllSnowColors=true;
    this.terrainGeometry.attributes.color.needsUpdate=true;
  }

  makeVillage() {
    const existingRoots=new Set(this.scene.children);this.smokeEmitters=[];this.lanternLights=[];this.windowAreaLights=[];
    const timberMap=this.surfaceTexture('timber','timber-albedo-v1-q95.webp'),snowMap=this.surfaceTexture('snow','snow-albedo-v1-q95.webp',26,29.6);
    this.makeTimberVillage(timberMap,snowMap);this.makeNaturalForest(snowMap);this.makeChimneySmoke();this.makeForegroundBoughs(snowMap);this.makeMagicMotes();
    this.makeAlpineValley();this.makeVillageSquare();
    const outskirts=new THREE.Mesh(new THREE.PlaneGeometry(156,88),new THREE.MeshBasicMaterial({color:0x6e86a1}));
    outskirts.renderOrder=11;
    outskirts.rotation.x=-Math.PI/2;outskirts.position.set(0,-.31,-13);outskirts.name='snow-beyond-village';this.scene.add(outskirts);
    const poleMat=new THREE.MeshStandardMaterial({color:0x253845,metalness:.55,roughness:.35}),lampGlass=new THREE.MeshStandardMaterial({color:0xffe0ae,emissive:0xffba67,emissiveIntensity:1.35,roughness:.30});lampGlass.name='lantern-glass';
    shadeLanternGlass(lampGlass);
    [-9.2, 9.2].forEach(x => {
      const z = .7, y = -.25 + this.terrainHeightAt(x, z), pole = new THREE.Mesh(new THREE.CylinderGeometry(.065, .11, 3.35, 10), poleMat); pole.position.set(x, y + 1.65, z); pole.castShadow = true; this.scene.add(pole);
      const arm = new THREE.Mesh(new THREE.BoxGeometry(.65, .07, .08), poleMat); arm.position.set(x + (x < 0 ? .27 : -.27), y + 3.25, z); this.scene.add(arm);
      const lantern = new THREE.Mesh(new THREE.BoxGeometry(.36, .43, .34), lampGlass); lantern.position.set(x + (x < 0 ? .47 : -.47), y + 3.02, z); this.scene.add(lantern);
      const roof = new THREE.Mesh(new THREE.ConeGeometry(.32, .18, 4), poleMat); roof.position.set(lantern.position.x, y + 3.32, z); roof.rotation.y = Math.PI / 4; this.scene.add(roof);
      const base=new THREE.Mesh(new THREE.BoxGeometry(.40,.045,.38),poleMat);base.position.set(lantern.position.x,y+2.79,z);this.scene.add(base);
      for(const sx of [-1,1])for(const sz of [-1,1]){const frame=new THREE.Mesh(new THREE.BoxGeometry(.026,.45,.026),poleMat);frame.position.set(lantern.position.x+sx*.181,y+3.02,z+sz*.171);frame.castShadow=true;this.scene.add(frame);}
      const glow=new THREE.PointLight(0xffc27a,4.7,7,2);glow.position.copy(lantern.position);this.scene.add(glow);
      this.lanternPools?.value[this.lanternLights.length].set(glow.position.x, glow.position.z, .165, 0);
      this.lanternLights.push(glow);
    });

    this.batchStaticMeshes(this.scene.children.filter(root=>root!==this.clockTower&&!root.userData.courtyard&&!existingRoots.has(root)));
  }
  finishWorkerMaterials(root) {
    this.workerSurfaces||={cloth:makeDetailSurface('cloth'),knit:makeDetailSurface('knit'),leather:makeDetailSurface('leather')};
    const seen=new Set();root.traverse(object=>{if(!object.isMesh)return;const material=object.material;if(seen.has(material))return;seen.add(material);
      const name=material.name||'';
      // Use the dyed vertex colour for snow bounce so leather stays brown.
      if(name.startsWith('reference-')){
        const level=name.includes('skin')||name.includes('portrait')?.21:name.includes('nose')?.28:.125;
        material.onBeforeCompile=shader=>{
          shader.fragmentShader=shader.fragmentShader.replace('#include <color_fragment>',
            '#include <color_fragment>\ntotalEmissiveRadiance+=diffuseColor.rgb*'+level.toFixed(3)+';');
        };
        material.customProgramCacheKey=()=>'keeper-bounce-'+level;
      }
      const surface = name==='reference-snow-jersey'?'cloth':name==='reference-headband'||name.includes('wool')?'knit':
        name==='reference-brown-mittens'||name==='reference-winter-leather'?'leather':null;
      if(surface){material.bumpMap=this.workerSurfaces[surface];material.bumpScale=surface==='leather'?.003:.004;}
      if(name.includes('wool'))material.bumpScale=.009;
      material.needsUpdate=true;
    });
  }
  makeNaturalForest(snowMap) {
    this.forestBarkTexture=makeDetailSurface('bark',128);
    this.forestNeedleTexture=makeNeedleSurfaceTexture();
    const bark=new THREE.MeshStandardMaterial({color:0x4a4637,bumpMap:this.forestBarkTexture,bumpScale:.014,roughness:.97});
    const needles=new THREE.MeshStandardMaterial({color:0x397057,vertexColors:true,bumpMap:this.forestNeedleTexture,bumpScale:.012,roughness:.96});
    const snow=new THREE.MeshStandardMaterial({color:0xd7e5ef,map:snowMap,bumpMap:this.snowMicroTexture,bumpScale:.011,vertexColors:true,roughness:.97});
    const distantNeedles=new THREE.MeshStandardMaterial({color:0x477076,vertexColors:true,roughness:1});
    const distantSnow=new THREE.MeshStandardMaterial({color:0xb5cbd8,vertexColors:true,roughness:1});
    const narrow=this.host.clientWidth<700, sides=4;
    const bough=makeForestBoughGeometry(false,sides), snowBough=makeForestBoughGeometry(true,sides);
    const distantBough=makeForestBoughGeometry(false,4), distantCap=makeForestBoughGeometry(true,4);
    const dummy=new THREE.Object3D(), color=new THREE.Color();

    this.naturalTrees=[];

    const grove=[
      [-22.1,-15.8,7.3,2.1],[-25.7,-22.9,5.8,1.95],[-12.7,-25.1,7.6,2.4],
      [-4.7,-20.0,6.7,1.86],[4.2,-22.8,5.9,1.94],[12.6,-26.7,7.6,2.38],
      [21.2,-15.7,6.3,2.22],[26.6,-23.3,7.8,2.16],
    ];
    const ridge=[
      [-27.7,-31.8,7.5,1.9],[-23.2,-31.3,6.6,1.62],[-18.7,-30.2,8.05,2.05],[-15.8,-32.0,7.0,1.83],
      [-8.5,-31.7,6.1,1.62],[-5.5,-30.8,5.3,1.38],[-1.9,-32.0,5.3,1.56],
      [1.45,-31.2,4.9,1.63],[9.4,-31.8,6.25,1.68],[15.7,-30.8,7.4,1.81],
      [19.2,-31.8,8.6,2.0],[26.1,-31.3,6.5,1.76],
    ];

    const addInstances=(parent,name,geometry,material,placements)=>{
      const instances=new THREE.InstancedMesh(geometry,material,placements.length);
      instances.name=name;
      instances.renderOrder=parent===this.scene?4:3;
      placements.forEach(({x,y,z,yaw,pitch,roll,width,depth,length,tint},i)=>{
        dummy.position.set(x,y,z);
        dummy.rotation.set(pitch,yaw,roll,'YXZ');
        dummy.scale.set(width,depth,length);
        dummy.updateMatrix();
        instances.setMatrixAt(i,dummy.matrix);
        instances.setColorAt(i,color.setRGB(tint*.97,tint,Math.min(1,tint*1.025)));
      });
      instances.computeBoundingSphere();
      parent.add(instances);
    };

    const crown=([x,z,height,radius],seed,far)=>{
      const floor=this.groundAt(x,z)-.045;
      const sprays=[],loads=[];
      const levels=far ? 8 : narrow ? 11 : 14;
      const add=(px,py,pz,yaw,length,width,depth,tint,pitch=0,roll=0)=>{
        const part={x:px,y:py,z:pz,yaw,length,width,depth,tint,pitch,roll};
        sprays.push(part);
        return part;
      };
      const bend=(u,axis)=>radius*.084*u*u*Math.sin(seed*1.66+axis);
      for(let level=0; level<levels; level++){
        const u=.12+.82*level/(levels-1);
        const taper=Math.pow(1-u,.61);
        const branchCount=far ? 4 : 5;
        const rootX=x+bend(u,0),rootZ=z+bend(u,1.6);
        for(let branch=0;branch<branchCount;branch++){
          const key=level*19+branch;
          const noise=offset=>hash2(key+offset*127,seed+8.3);
          const yaw=branch/branchCount*Math.PI*2+level*1.71+seed*.74+(noise(1)-.5)*.44;
          const y=floor+height*u+(noise(2)-.5)*height/levels*.90;
          const length=radius*taper*(.81+.50*noise(3));
          const width=length*(1.24+.36*noise(4));
          const pitch=.09+.15*noise(5)-.30*u;
          const roll=(noise(6)-.5)*.44;
          const tint=.77+.23*noise(7);
          const main=add(rootX,y,rootZ,yaw,length,width,length*(1.11+.32*noise(8)),tint,pitch,roll);
          if(noise(9)>.22+.22*u)loads.push({...main,width:width*(.73+.19*noise(11)),tint:.83+.17*noise(12)});
          if(far)continue;
          for(const side of [-1,1]){
            const at=side===-1?.30+.18*noise(13):.48+.15*noise(14);
            const branchX=rootX+Math.sin(yaw)*length*at,branchZ=rootZ+Math.cos(yaw)*length*at;
            const branchY=y-length*(.085*Math.sin(Math.PI*at)+Math.sin(pitch)*at);
            const twig=length*(.46+.20*noise(side===-1?15:16));
            add(branchX,branchY,branchZ,yaw+side*(.67+.46*noise(17)),twig,twig*1.23,twig*1.23,tint*(.84+.16*noise(18)),pitch+.25*side,.12*side);
          }
        }
      }
      for(let i=0;i<8;i++){
        const u=.831+i*.021,length=radius*(.38-i*.033);
        add(x+bend(u,0),floor+height*u,z+bend(u,1.6),seed+i*2.4,length,length*1.14,length,.84+i*.019,-.58-i*.112);
      }
      return {floor,sprays,loads,bend};
    };

    grove.forEach((spec,seed)=>{
      const [x,z,height,radius]=spec;
      const {floor,sprays,loads,bend}=crown(spec,seed,false);
      const group=new THREE.Group();
      group.name='natural-background-spruce';
      group.userData={height,radius,seed,sprays:sprays.length,snowLoads:loads.length};
      const trunkGeometry=new THREE.CylinderGeometry(.026,.108*radius,height*.98,7,5);
      const vertices=trunkGeometry.attributes.position;
      for(let i=0;i<vertices.count;i++){
        const u=vertices.getY(i)/height+.49;
        vertices.setX(i,vertices.getX(i)+bend(u,0));
        vertices.setZ(i,vertices.getZ(i)+bend(u,1.6));
      }
      trunkGeometry.computeVertexNormals();
      const trunk=new THREE.Mesh(trunkGeometry,bark);
      trunk.position.set(x,floor+height*.49,z);
      trunk.name='spruce-trunk';
      group.add(trunk);
      addInstances(group,'spruce-needle-sprays',bough,needles,sprays);
      addInstances(group,'snow-resting-on-branches',snowBough,snow,loads);
      this.scene.add(group);
      this.naturalTrees.push(group);
    });

    // Low-detail trees along the ridge are batched by material. Fog separates their
    // silhouettes from the nearer grove using their actual depth in the scene.
    const farSprays=[],farSnow=[],farTrunks=[];
    ridge.forEach((spec,seed)=>{
      const [x,z,height,radius]=spec;
      const {floor,sprays,loads}=crown(spec,seed+23,true);
      farTrunks.push({x,y:floor+height*.46,z,yaw:seed,pitch:0,roll:0,width:radius,depth:height*.92,length:radius,tint:.8});
      farSprays.push(...sprays);
      farSnow.push(...loads);
    });
    addInstances(this.scene,'distant-spruce-trunks',new THREE.CylinderGeometry(.018,.10,1,5),bark,farTrunks);
    addInstances(this.scene,'distant-spruce-ridge',distantBough,distantNeedles,farSprays);
    addInstances(this.scene,'snow-on-distant-spruces',distantCap,distantSnow,farSnow);
  }
  makeTimberVillage(timberMap,snowMap) {
    this.windowInteriorMaterials=[0xffdaa8,0xffb879].map(color=>new THREE.MeshStandardMaterial({color,emissive:color,emissiveIntensity:1.15,roughness:.98}));
    for(const material of this.windowInteriorMaterials)this.lightOccupiedWindows(material);
    const trim=new THREE.MeshStandardMaterial({color:0xd2b78d,map:timberMap,roughness:.85}),darkWood=new THREE.MeshStandardMaterial({color:0x514534,map:timberMap,roughness:.93}),metal=new THREE.MeshStandardMaterial({color:0x403e35,metalness:.62,roughness:.38}),stone=new THREE.MeshStandardMaterial({color:0x637079,roughness:.95}),roofMaterial=new THREE.MeshStandardMaterial({color:0x34444a,roughness:.84,metalness:.08}),snowMaterial=new THREE.MeshStandardMaterial({color:WINTER_LIGHTING.snow,map:snowMap,bumpMap:this.snowMicroTexture,bumpScale:.014,roughness:.96}),insideMaterial=new THREE.MeshStandardMaterial({color:0x6a4930,emissive:0x4a2b13,emissiveIntensity:.38,roughness:.96,side:THREE.BackSide}),glassMaterial=new THREE.MeshPhysicalMaterial({color:0xffe2af,emissive:0xffb45c,emissiveIntensity:.30,transparent:true,opacity:.22,roughness:.31,metalness:0,clearcoat:.32,depthWrite:false});
    addCabinGlassFrost(glassMaterial);
    for(const material of [trim,darkWood,metal,stone,roofMaterial,snowMaterial,glassMaterial]){
      material.userData.shellLit=true;
    }
    const curtainGeometry = makeCabinCurtain();
    const curtainMaterial = new THREE.MeshStandardMaterial({
      color: 0xb29871, vertexColors: true, emissive: 0x9b592e,
      emissiveIntensity: .30, roughness: .98, side: THREE.DoubleSide,
    });
    this.timberEndTexture=makeDetailSurface('endgrain',128);this.timberEndTexture.colorSpace=THREE.SRGBColorSpace;
    const endMaterial=new THREE.MeshStandardMaterial({color:0xc5ab85,map:this.timberEndTexture,roughness:.93}),capGeometry=new THREE.PlaneGeometry(.172,.122),beamCache=new Map(),wireMaterial=new THREE.MeshStandardMaterial({color:0x344539,roughness:.78}),clipMaterial=metal;
    this.cabinBulbData=[];this.cabinGarlandEmitters=[];this.timberHouses=[];
    const beamGeometry=length=>{const key=length.toFixed(4);if(!beamCache.has(key)){const g=makeGiftBoxGeometry(length,.15,.20,1),p=g.attributes.position,n=g.attributes.normal,uv=g.attributes.uv;for(let i=0;i<p.count;i++){if(Math.abs(n.getZ(i))>.5)uv.setXY(i,p.getX(i)/2.1,.03+(p.getY(i)/.15+.5)*.105);else uv.setXY(i,p.getZ(i)*1.5+.25,.03+(p.getY(i)/.15+.5)*.105);}beamCache.set(key,g);}return beamCache.get(key);};
    const specs=[[-8.6,-11.8,5.8,3.0,4.8,0],[-16.4,-20,6.3,3.78,5.3,1],[-23.1,-28,6.6,3.10,5.5,2],[8.8,-12.2,5.9,3.0,4.9,3],[16.8,-21.1,6.4,3.5,5.4,4],[23.3,-28.5,6.7,3.15,5.6,5]];
    const palette=[0xffcba0,0xd1ae8a,0xc3ad91,0xe6bb8e,0xe6bc9c,0xbcb39e],xAxis=new THREE.Vector3(1,0,0),zAxis=new THREE.Vector3(0,0,1);
    this.cabinGarlandMap = makeCabinGarlandMap(specs.length);
    for(const [x,z,w,h,d,seed] of specs){
      const group=new THREE.Group();group.name='authentic-timber-cabin';group.position.set(x,this.groundAt(x,z)-.06,z);group.rotation.y=[.23,.37,.11,-.26,-.12,-.42][seed];group.userData={width:w,wallHeight:h,depth:d,seed,doorHeight:2.0};this.scene.add(group);this.timberHouses.push(group);
      const woods=[.96,1,1.035].map(shade=>new THREE.MeshStandardMaterial({color:new THREE.Color(palette[seed]).multiplyScalar(shade),map:timberMap,bumpMap:timberMap,bumpScale:.010,roughness:.87}));
      const add=(geometry,material,p=[0,0,0])=>{const mesh=new THREE.Mesh(geometry,material);mesh.position.fromArray(p);mesh.castShadow=mesh.receiveShadow=true;group.add(mesh);return mesh;};
      add(new THREE.BoxGeometry(w+.18,.32,d+.18),stone,[0,.015,0]);
      const room=add(new THREE.BoxGeometry(w-.32,h-.12,d-.32),insideMaterial,[0,.14+(h-.12)/2,0]);room.castShadow=false;
      const front=d/2,windows=[{x:-w*.28,y:1.55,w:1.0,h:1.10},{x:w*.28,y:1.55,w:1.0,h:1.10}],rowCount=Math.ceil(h/.165),pitch=h/rowCount;
      const beam=(a,b,material)=>{const delta=b.clone().sub(a),length=delta.length();if(length<.025)return;const mesh=add(beamGeometry(length),material);mesh.position.copy(a).add(b).multiplyScalar(.5);mesh.quaternion.setFromUnitVectors(xAxis,delta.clone().normalize());for(const side of [-1,1]){const cap=add(capGeometry,endMaterial);cap.position.copy(mesh.position).addScaledVector(delta,.5*side);cap.position.addScaledVector(delta.clone().normalize(),side*.0015);cap.quaternion.setFromUnitVectors(zAxis,delta.clone().normalize().multiplyScalar(side));cap.castShadow=false;}};
      for(let row=0;row<rowCount;row++){
        const y=.14+(row+.5)*pitch,extension=row%2===0?.14:0,material=woods[(row+seed)%3];
        let intervals=[[-w/2-extension,w/2+extension]],holes=[];
        if(y<2.14)holes.push([-.49,.49]);for(const window of windows)if(Math.abs(y-window.y)<window.h/2+.025)holes.push([window.x-window.w/2-.015,window.x+window.w/2+.015]);
        for(const [left,right] of holes){const next=[];for(const [a,b] of intervals){if(a<left)next.push([a,Math.min(left,b)]);if(b>right)next.push([Math.max(right,a),b]);}intervals=next.filter(([a,b])=>b>a+.025);}
        for(const [a,b] of intervals)beam(new THREE.Vector3(a,y,front),new THREE.Vector3(b,y,front),material);
        beam(new THREE.Vector3(-w/2-extension,y,-front),new THREE.Vector3(w/2+extension,y,-front),material);
        for(const side of [-1,1]){const e=row%2?.14:0;beam(new THREE.Vector3(side*w/2,y,-d/2-e),new THREE.Vector3(side*w/2,y,d/2+e),material);}
      }
      // Solid jambs and recessed glazing sit in the actual openings in the beams.
      for(const window of windows){
        const {x:wx,y:wy,w:ww,h:wh}=window;
        for(const side of [-1,1]){add(makeGiftBoxGeometry(.095,wh+.23,.22),trim,[wx+side*(ww/2+.04),wy,front+.015]);add(makeGiftBoxGeometry(ww+.24,.095,.22),trim,[wx,wy+side*(wh/2+.04),front+.015]);}
        const pane=add(new THREE.PlaneGeometry(ww-.035,wh-.035),glassMaterial,[wx,wy,front+.025]);pane.castShadow=false;pane.renderOrder=1;
        const interiorMaterial=this.windowInteriorMaterials[(seed+(wx>0?1:0))%2],warmColor=interiorMaterial.color;
        const interior=add(new THREE.PlaneGeometry(ww-.045,wh-.045),interiorMaterial,[wx,wy,front-.24]);interior.castShadow=false;
        const roomUV=interior.geometry.attributes.uv;
        for(let v=0;v<roomUV.count;v++)roomUV.setX(v,roomUV.getX(v)+2*(2*seed+(wx>0?1:0)));
        if((seed===0||seed===3)&&(this.host.clientWidth>=700||wx<0)){
          // Project each window onto the fixed XZ grid, even when snow depth changes.
          const wash=this.terrainGeometry.attributes.windowLight.array;
          const cos=Math.cos(group.rotation.y),sin=Math.sin(group.rotation.y);
          for(let i=0;i<wash.length;i++){
            const dx=this.terrainXs[i]-x,dz=this.terrainZs[i]-z;
            const distance=sin*dx+cos*dz-front;
            if(distance<0||distance>5.8)continue;
            const offset=cos*dx-sin*dz-wx;
            const u=offset/(.83+.24*distance);
            const fade=Math.max(0,1-u*u-(distance/5.8)**2);
            wash[i]+=.65*fade*fade*(.67+.33*smoothstep(.02,.23,Math.abs(offset)));
          }
          const light=new THREE.RectAreaLight(warmColor,8.4,ww-.08,wh-.10);light.name='warm-window-area';
          light.position.set(wx,wy,front+.13);light.rotation.y=Math.PI;group.add(light);this.windowAreaLights.push(light);
        }
        add(new THREE.BoxGeometry(.034,wh,.08),darkWood,[wx,wy,front+.055]);add(new THREE.BoxGeometry(ww,.034,.08),darkWood,[wx,wy,front+.055]);
        const sill=add(makeGiftBoxGeometry(ww+.30,.10,.34),trim,[wx,wy-wh/2-.10,front+.055]);sill.name='timber-window-sill';
        const cap=add(makeGiftBoxGeometry(ww+.22,.055,.29),snowMaterial,[wx,wy-wh/2-.023,front+.06]);cap.name='snow-on-window-sill';
        for (const side of [-1,1]) {
          const curtain = add(curtainGeometry, curtainMaterial, [wx + side * ww * .362, wy, front - .151]);
          curtain.scale.set(-side * ww * .25, wh * .96, ww * .23);
          curtain.castShadow = false;
        }
      }
      const doorWidth=.90,doorHeight=2.0;
      for(let plank=0;plank<5;plank++)add(makeGiftBoxGeometry(doorWidth/5-.007,doorHeight,.10),darkWood,[-doorWidth/2+(plank+.5)*doorWidth/5,.14+doorHeight/2,front+.006]);
      for(const side of [-1,1])add(makeGiftBoxGeometry(.10,2.13,.19),trim,[side*.505,1.16,front+.02]);add(makeGiftBoxGeometry(1.11,.10,.19),trim,[0,2.23,front+.02]);
      for(const y of [.61,1.71])add(new THREE.BoxGeometry(.29,.035,.025),metal,[-.28,y,front+.075]);const handle=add(new THREE.CylinderGeometry(.019,.019,.16,10),metal,[.28,1.14,front+.095]);handle.rotation.z=Math.PI/2;const spindle=add(new THREE.CylinderGeometry(.014,.014,.05,8),metal,[.23,1.14,front+.074]);spindle.rotation.x=Math.PI/2;
      add(makeGiftBoxGeometry(1.30,.15,.64),stone,[0,.045,front+.28]);
      const rise=1.35+w*.025,ridge=.14+h+rise,edgeX=w/2+.32,eave=.14+h-rise*.32/(w/2),roofD=d+.64,slope=Math.hypot(edgeX,ridge-eave),angle=Math.atan2(ridge-eave,edgeX);
      const fasciaMaterial = trim.clone();
      const roofSnowMaterial = snowMaterial.clone();
      const gableShape=new THREE.Shape();gableShape.moveTo(-w/2,.14+h);gableShape.lineTo(0,ridge);gableShape.lineTo(w/2,.14+h);gableShape.closePath();const gableGeometry=mapSurfaceUV(new THREE.ShapeGeometry(gableShape)),gable=add(gableGeometry,woods[1],[0,0,front]);gable.name='timber-cabin-gable';const rearGable=add(gableGeometry,woods[1],[0,0,-front]);rearGable.rotation.y=Math.PI;
      const gableRows=Math.ceil(rise/.165);for(let row=0;row<gableRows;row++){const y=.14+h+(row+.5)*rise/gableRows,half=w/2*(1-(y-.14-h)/rise);for(const side of [-1,1])beam(new THREE.Vector3(-half,y,side*front),new THREE.Vector3(half,y,side*front),woods[row%3]);}
      for(const side of [-1,1]){
        const roof=add(new THREE.BoxGeometry(slope,.13,roofD),roofMaterial,[side*edgeX/2,(ridge+eave)/2,0]);roof.rotation.z=-side*angle;
        const cap=add(mapSurfaceUV(makeGiftBoxGeometry(slope*.995,.105,roofD*.995),2.2,26,29.6),roofSnowMaterial);cap.name='snow-roof-cap';cap.position.copy(roof.position).add(new THREE.Vector3(side*Math.sin(angle),Math.cos(angle),0).multiplyScalar(.125));cap.rotation.copy(roof.rotation);
        for(const zz of [-roofD/2-.02,roofD/2+.02]){const fascia=add(makeGiftBoxGeometry(slope,.135,.12),zz>0?fasciaMaterial:trim,[side*edgeX/2,(ridge+eave)/2-.07,zz]);fascia.rotation.z=-side*angle;}
        add(makeGiftBoxGeometry(.14,.16,roofD+.12),trim,[side*edgeX,eave-.07,0]);
      }
      add(makeGiftBoxGeometry(.20,.14,roofD+.10),roofSnowMaterial,[0,ridge+.11,0]);
      const chimneyX=(seed%2?-.26:.25)*w,chimneyZ=-d*.20,chimneyY=ridge-.6,chimney=add(new THREE.BoxGeometry(.40,1.2,.43),stone,[chimneyX,chimneyY,chimneyZ]);add(makeGiftBoxGeometry(.52,.10,.56),snowMaterial,[chimneyX,chimneyY+.66,chimneyZ]);
      group.updateMatrixWorld(true);this.smokeEmitters.push(group.localToWorld(new THREE.Vector3(chimneyX,chimneyY+.79,chimneyZ)));
      if(seed===0||seed===3){const plaque=add(makeGiftBoxGeometry(1.50,.32,.09),darkWood,[0,2.60,front+.10]),canvas=document.createElement('canvas');canvas.width=512;canvas.height=96;const ctx=canvas.getContext('2d');ctx.fillStyle='#f3ddb1';ctx.font='bold 75px Georgia';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(seed===0?'ПЕКАРНЯ':'КАФЕ',256,51);const texture=new THREE.CanvasTexture(canvas);texture.colorSpace=THREE.SRGBColorSpace;const label=add(new THREE.PlaneGeometry(1.39,.26),new THREE.MeshBasicMaterial({map:texture,transparent:true,alphaTest:.25}),[0,2.60,front+.147]);label.castShadow=false;}
      // Cable follows the wooden fascia, with a fixing at every short bay.
      const cableZ=roofD/2+.10,control=[new THREE.Vector3(-edgeX,eave-.08,cableZ),new THREE.Vector3(0,ridge-.08,cableZ),new THREE.Vector3(edgeX,eave-.08,cableZ)],path=[],fixings=[];
      for(let side=0;side<2;side++){
        const a=control[side],b=control[side+1],bays=Math.ceil(a.distanceTo(b)/.62);for(let bay=0;bay<bays;bay++){
          const left=a.clone().lerp(b,bay/bays),right=a.clone().lerp(b,(bay+1)/bays);fixings.push(left);
          for(let step=0;step<5;step++){const u=step/5,p=left.clone().lerp(right,u);p.y-=.022*Math.sin(Math.PI*u);path.push(p);}
        }
      }
      path.push(control[2]);fixings.push(control[2]);const curvePath=new THREE.CurvePath();for(let i=1;i<path.length;i++)curvePath.add(new THREE.LineCurve3(path[i-1],path[i]));
      const cable=add(new THREE.TubeGeometry(curvePath,path.length*2,.007,5,false),wireMaterial);cable.name='cabin-garland-attached-to-fascia';cable.userData={fixingCount:fixings.length,maxSag:.022};
      for(const p of fixings)add(new THREE.BoxGeometry(.026,.030,.050),clipMaterial,[p.x,p.y,p.z-.008]);
      const count=Math.ceil(curvePath.getLength()/.20),first=this.cabinBulbData.length;group.updateMatrixWorld(true);
      if (count > CABIN_GARLAND_MAP_WIDTH) throw new Error('Cabin garland exceeds the light map width.');
      const row = seed * 2;
      const pixels = this.cabinGarlandMap.image.data;
      const profile = {
        inverse: group.matrixWorld.clone().invert(),
        eaves: new THREE.Vector4(edgeX, ridge-.13, (ridge-eave)/edgeX, count),
        row,
        front: cableZ,
      };
      for (const material of [...woods, fasciaMaterial, roofSnowMaterial]) {
        material.userData.shellLit=true;
        attachCabinGarlandLighting(material, this.cabinGarlandMap, profile);
      }
      for (let i = 0; i < count; i++) {
        const local = curvePath.getPoint(i/(count-1));
        local.y -= .050;
        const offset = (row * CABIN_GARLAND_MAP_WIDTH + i) * 4;
        pixels.set([local.x, local.y, local.z, 1], offset);
        this.cabinGarlandEmitters.push({index: first + i, offset: offset + CABIN_GARLAND_MAP_WIDTH * 4});
        const p = group.localToWorld(local);
        this.cabinBulbData.push({p,seed:i+seed*41,hue:i%7===0?.00:i%7===3?.36:i%7===5?.58:.11,warm:i%7!==0&&i%7!==3&&i%7!==5});
      }
      group.userData.garland={firstIndex:first,bulbs:count,fixings:fixings.length,cableLength:curvePath.getLength(),cableZ,fasciaFaceZ:roofD/2+.08,anchors:fixings.map(p=>p.toArray()),polyline:path.map(p=>p.toArray())};
    }
    this.appendStoryVillage();
    const count=this.cabinBulbData.length,dummy=new THREE.Object3D();this.cabinBulbs=new THREE.InstancedMesh(new THREE.SphereGeometry(1,6,4),new THREE.MeshBasicMaterial({color:0xffffff,toneMapped:false}),count);this.cabinBulbs.name='cabin-garland-bulbs';this.cabinSockets=new THREE.InstancedMesh(new THREE.CylinderGeometry(.013,.017,.028,6),wireMaterial,count);this.cabinSockets.name='cabin-garland-sockets';
    for(let i=0;i<count;i++){const b=this.cabinBulbData[i];dummy.position.copy(b.p);dummy.rotation.set(0,0,0);dummy.scale.setScalar(.028);dummy.updateMatrix();this.cabinBulbs.setMatrixAt(i,dummy.matrix);this.cabinBulbs.setColorAt(i,new THREE.Color(0,0,0));dummy.position.y+=.033;dummy.scale.setScalar(1);dummy.updateMatrix();this.cabinSockets.setMatrixAt(i,dummy.matrix);}
    this.scene.add(this.cabinBulbs,this.cabinSockets);this.cabinColor=new THREE.Color();
  }
  updateVillageGarlands(t) {
    if(!this.cabinBulbs)return;
    const mode=this.garlandMode||0,color=this.cabinColor;
    if (mode === this.lastCabinMode && (mode === 3 || t - this.lastCabinFrame < 1/24)) return;
    this.lastCabinMode=mode;
    this.lastCabinFrame=t;
    for(let i=0;i<this.cabinBulbData.length;i++){const b=this.cabinBulbData[i],wave=.93+.07*Math.sin(t*.75-b.seed*.13);if(mode===3)color.setRGB(.009,.012,.010);else if(mode===1||b.warm&&mode!==2)color.setRGB(1,.66,.29).multiplyScalar(1.60*wave);else color.setHSL(b.hue,.76,.55).multiplyScalar((mode===2?1.7:1.8)*wave);this.cabinBulbs.setColorAt(i,color);}this.cabinBulbs.instanceColor.needsUpdate=true;
    const pixels = this.cabinGarlandMap.image.data;
    for (const emitter of this.cabinGarlandEmitters) {
      const offset = emitter.offset;
      if (mode === 3) color.setRGB(0,0,0);
      else this.cabinBulbs.getColorAt(emitter.index, color);
      color.toArray(pixels, offset);
    }
    this.cabinGarlandMap.needsUpdate = true;
  }
  storyResources() {
    if(this.storyAssets)return this.storyAssets;
    const foliage=new THREE.MeshStandardMaterial({color:0x40885a,emissive:0x0b2317,vertexColors:true,roughness:.94});
    const ring=new THREE.TorusGeometry(.225,.042,6,28);ring.setAttribute('color',new THREE.Float32BufferAttribute(new Float32Array(ring.attributes.position.count*3).fill(1),3));
    return this.storyAssets={foliage,wood:new THREE.MeshStandardMaterial({color:0x514331,roughness:.95}),red:new THREE.MeshStandardMaterial({color:0xe54739,emissive:0x490d05,roughness:.57,metalness:.12,side:THREE.DoubleSide}),gold:new THREE.MeshStandardMaterial({color:0xe2bc71,roughness:.32,metalness:.64}),ice:new THREE.MeshPhysicalMaterial({color:0xb9d3df,roughness:.23,metalness:0,clearcoat:.65,clearcoatRoughness:.16}),needle:makeSpruceNeedleGeometry(),snow:makeBranchSnowGeometry(),stem:new THREE.CylinderGeometry(1,1,1,6),berry:new THREE.SphereGeometry(.025,8,6),icicle:new THREE.ConeGeometry(1,1,7),ring};
  }
  appendStoryVillage() {
    const assets=this.storyResources(),dummy=new THREE.Object3D(),color=new THREE.Color(),zAxis=new THREE.Vector3(0,0,1);
    for(const house of this.timberHouses){
      const front=house.userData.depth/2,centerY=1.58;
      const ring=new THREE.Mesh(assets.ring,assets.foliage);ring.position.set(0,centerY,front+.15);ring.castShadow=true;house.add(ring);
      const leaves=new THREE.InstancedMesh(assets.needle,assets.foliage,28);leaves.name='door-wreath-fir';
      for(let i=0;i<28;i++){const a=i/28*Math.PI*2;dummy.position.set(Math.cos(a)*.23,centerY+Math.sin(a)*.23,front+.17);dummy.rotation.set(Math.PI/2,a+.8,.12);dummy.scale.setScalar(.21);dummy.updateMatrix();leaves.setMatrixAt(i,dummy.matrix);color.setRGB(.83+.13*Math.sin(i*2.4),1,.86);leaves.setColorAt(i,color);}leaves.receiveShadow=true;house.add(leaves);
      const berries=new THREE.InstancedMesh(assets.berry,assets.red,9);berries.name='wreath-red-berries';
      for(let i=0;i<9;i++){const a=i/9*Math.PI*2+.25;dummy.position.set(Math.cos(a)*.22,centerY+Math.sin(a)*.22,front+.23);dummy.rotation.set(0,0,0);dummy.scale.setScalar(.8+(i%3)*.12);dummy.updateMatrix();berries.setMatrixAt(i,dummy.matrix);}house.add(berries);
      const bowY=centerY+.25;
      for(const side of [-1,1]){
        const points=[[0,0,0],[side*.09,.08,.015],[side*.16,.025,.025],[side*.13,-.055,.025],[side*.025,-.025,.015]].map(p=>new THREE.Vector3(p[0],bowY+p[1],front+.24+p[2]));
        const bow=new THREE.Mesh(makeRibbonGeometry(points,.065,18),assets.red);house.add(bow);
        const tail=new THREE.Mesh(makeRibbonGeometry([new THREE.Vector3(side*.02,bowY,front+.25),new THREE.Vector3(side*.075,bowY-.13,front+.26),new THREE.Vector3(side*.09,bowY-.24,front+.22)],.055,12),assets.red);house.add(tail);
      }
      const knot=new THREE.Mesh(new THREE.SphereGeometry(.048,8,6),assets.red);knot.position.set(0,bowY-.015,front+.26);house.add(knot);
      const bell=new THREE.Mesh(new THREE.ConeGeometry(.045,.07,10,1,true),assets.gold);bell.position.set(0,centerY-.03,front+.25);house.add(bell);
      const cord=new THREE.Mesh(new THREE.CylinderGeometry(.004,.004,.215,5),assets.gold);cord.position.set(0,centerY+.1125,front+.25);house.add(cord);
      const clapper=new THREE.Mesh(new THREE.SphereGeometry(.011,7,5),assets.gold);clapper.position.set(0,centerY-.069,front+.25);house.add(clapper);
      const path=house.userData.garland.polyline,count=house.userData.seed===0||house.userData.seed===3?28:18;
      const icicles=new THREE.InstancedMesh(assets.icicle,assets.ice,count);icicles.name='roof-icicles';
      for(let i=0;i<count;i++){
        const f=(i+.45)/count*(path.length-1),a=path[Math.floor(f)],b=path[Math.min(path.length-1,Math.floor(f)+1)],u=f-Math.floor(f),height=.08+.20*hash2(i+4,house.userData.seed+27);
        dummy.position.set(a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u+.045-height/2,a[2]-.065);dummy.rotation.set(0,0,Math.PI);dummy.scale.set(.015+.009*hash2(i,house.userData.seed),height,.015+.009*hash2(i,house.userData.seed));dummy.updateMatrix();icicles.setMatrixAt(i,dummy.matrix);
      }house.add(icicles);
    }
    // A single catenary-like span is fixed to the actual front roof ridges.
    const left=this.timberHouses.find(h=>h.userData.seed===0),right=this.timberHouses.find(h=>h.userData.seed===3);
    if(!left||!right)return;
    const anchor=house=>{const p=house.userData.garland.polyline.reduce((a,b)=>b[1]>a[1]?b:a);house.updateMatrixWorld(true);return house.localToWorld(new THREE.Vector3(p[0],p[1]+.08,p[2]+.015));};
    const a=anchor(left),b=anchor(right),points=[];
    for(let i=0;i<=48;i++){const u=i/48,p=a.clone().lerp(b,u);p.y-=1.3*4*u*(1-u);points.push(p);}
    const curve=new THREE.CatmullRomCurve3(points),wire=new THREE.Mesh(new THREE.TubeGeometry(curve,96,.009,5,false),new THREE.MeshStandardMaterial({color:0x3a463d,roughness:.76}));wire.name='village-festoon-wire';wire.userData.anchors=[a.toArray(),b.toArray()];wire.userData.maxSag=1.3;this.scene.add(wire);this.villageFestoon=wire;
    for(const [p,house] of [[a,left],[b,right]]){const hook=new THREE.Mesh(new THREE.TorusGeometry(.045,.011,5,12),assets.gold);hook.position.copy(p);house.getWorldQuaternion(hook.quaternion);this.scene.add(hook);}
    const before=this.cabinBulbData.length,count=72;
    for(let i=0;i<count;i++){const p=curve.getPoint((i+.5)/count);p.y-=.055;this.cabinBulbData.push({p,seed:i+900,hue:i%11===0?.00:i%13===0?.36:.11,warm:i%11!==0&&i%13!==0});}
    this.villageFestoon.userData.bulbs={first:before,count};
  }
  makeForegroundBoughs(snowMap) {
    const assets=this.storyResources();assets.foliage.bumpMap=this.forestNeedleTexture;assets.foliage.bumpScale=.009;assets.wood.bumpMap=this.forestBarkTexture;assets.wood.bumpScale=.010;
    const snow=new THREE.MeshStandardMaterial({color:WINTER_LIGHTING.snow,map:snowMap,vertexColors:true,roughness:.97}),stems=[],sprays=[],caps=[],up=new THREE.Vector3(0,1,0),dummy=new THREE.Object3D(),color=new THREE.Color();
    for(const side of [-1,1]){
      const root=new THREE.Vector3(side*10,this.groundAt(side*10,5.1)-.04,5.1);stems.push({a:root,b:root.clone().add(new THREE.Vector3(0,4.2,0)),width:.14});
      for(let level=0;level<3;level++){
      const base=new THREE.Vector3(side*10,.92+level*.85,5.1),end=new THREE.Vector3(side*(6.29+level*.43),.63+level*.70,5.35+level*.13);
      stems.push({a:base,b:end,width:.045-level*.007});
      for(let station=0;station<9;station++)for(const fork of [-1,1]){
        const u=.12+station*.11,p=base.clone().lerp(end,u);p.z+=fork*(.11+.06*(1-u));
        sprays.push({p,yaw:-side*Math.PI/2+fork*.53,scale:1.46+.30*(1-u),tint:.72+.10*station/6});
      }
      for(let i=0;i<5;i++){const u=.2+i*.16,p=base.clone().lerp(end,u);p.y+=.04;caps.push({p,yaw:side*Math.PI/2,width:.28,depth:.094,length:.61});}
    }}
    const wood=new THREE.InstancedMesh(assets.stem,assets.wood,stems.length);wood.name='foreground-fir-wood';
    stems.forEach((s,i)=>{dummy.position.copy(s.a).add(s.b).multiplyScalar(.5);dummy.quaternion.setFromUnitVectors(up,s.b.clone().sub(s.a).normalize());dummy.scale.set(s.width,s.a.distanceTo(s.b),s.width);dummy.updateMatrix();wood.setMatrixAt(i,dummy.matrix);});wood.castShadow=wood.receiveShadow=true;this.scene.add(wood);
    const needles=new THREE.InstancedMesh(makeFirSprayGeometry(),assets.foliage,sprays.length);needles.name='foreground-snowy-fir-boughs';
    sprays.forEach((s,i)=>{dummy.position.copy(s.p);dummy.rotation.set(.12,s.yaw,0);dummy.scale.setScalar(s.scale);dummy.updateMatrix();needles.setMatrixAt(i,dummy.matrix);color.setRGB(s.tint*.95,s.tint,s.tint*.94);needles.setColorAt(i,color);});needles.receiveShadow=true;this.scene.add(needles);
    const loads=new THREE.InstancedMesh(assets.snow,snow,caps.length);loads.name='snow-on-foreground-boughs';
    caps.forEach((s,i)=>{dummy.position.copy(s.p);dummy.rotation.set(.08,s.yaw,0);dummy.scale.set(s.width,s.depth,s.length);dummy.updateMatrix();loads.setMatrixAt(i,dummy.matrix);loads.setColorAt(i,new THREE.Color(.94,.97,1));});loads.castShadow=loads.receiveShadow=true;this.scene.add(loads);
    this.foregroundBoughs=[wood,needles,loads];
  }
  makeMagicMotes() {
    const count=this.host.clientWidth<700?64:112,positions=new Float32Array(count*3),sizes=new Float32Array(count);
    for(let i=0;i<count;i++){positions[i*3]=hash2(i,741)*Math.PI*2;positions[i*3+1]=.12+hash2(i,742)*.38;positions[i*3+2]=hash2(i,743);sizes[i]=.65+hash2(i,744)*.8;}
    const geometry=new THREE.BufferGeometry();geometry.setAttribute('position',new THREE.BufferAttribute(positions,3));geometry.setAttribute('magicSize',new THREE.BufferAttribute(sizes,1));
    this.magicGain={value:1};
    const material=new THREE.PointsMaterial({map:makeStorySparkTexture(),color:0xffd48a,size:.10,transparent:true,opacity:.82,depthWrite:false,blending:THREE.AdditiveBlending,toneMapped:false});
    material.onBeforeCompile=shader=>{
      shader.uniforms.winterMagicTime=this.skyUniforms.time;shader.uniforms.winterMagicGain=this.magicGain;
      shader.vertexShader='attribute float magicSize;uniform float winterMagicTime;varying float vMagicFade;\n'+shader.vertexShader.replace('#include <begin_vertex>',`#include <begin_vertex>
float life=fract(position.z+winterMagicTime*.035);
float angle=position.x+winterMagicTime*.16+life*1.8;
float radius=.35+2.6*pow(1.0-life,.90)+position.y;
transformed=vec3(cos(angle)*radius,.15+life*5.9,sin(angle)*radius);
float twinkle=.35+.65*pow(.5+.5*sin(winterMagicTime*1.6+position.x*7.0),3.0);
vMagicFade=smoothstep(0.0,.12,life)*(1.0-smoothstep(.78,1.0,life))*twinkle*smoothstep(1.7,3.5,winterMagicTime);`).replace('gl_PointSize = size;','gl_PointSize = size * magicSize;');
      shader.fragmentShader='varying float vMagicFade;uniform float winterMagicGain;\n'+shader.fragmentShader.replace('#include <map_particle_fragment>','#include <map_particle_fragment>\ndiffuseColor.a*=vMagicFade*winterMagicGain;diffuseColor.rgb*=2.2;');
    };material.customProgramCacheKey=()=> 'nytree-storybook-motes-v1';
    const points=new THREE.Points(geometry,material);points.name='golden-winter-wishes';points.frustumCulled=false;this.scene.add(points);this.magicMotes=points;
  }

  makeAtmosphere() {
    this.heightFog={value:.017};
    this.shellLights={
      burstCount:{value:0},
      burstCenter:{value:Array.from({length:BURST_SLOTS},()=>new THREE.Vector4())},
      burstEnergy:{value:Array.from({length:BURST_SLOTS},()=>new THREE.Color())}
    };
    this.skyUniforms={
      moonDirection:{value:new THREE.Vector3(-.3,.16,-1).normalize()},
      noiseMap:{value:makeSkyNoise()}, time:{value:0},
      shellPosition:{value:new THREE.Vector3()},shellColor:{value:new THREE.Color()},shellFlash:{value:0}
    };
    const material=new THREE.ShaderMaterial({
      uniforms:this.skyUniforms,side:THREE.BackSide,depthWrite:false,fog:false,toneMapped:false,
      vertexShader:`
varying vec3 vWinterSkyDirection;
void main(){
  vWinterSkyDirection=position;
  gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);
  gl_Position.z=gl_Position.w;
}`,
      fragmentShader:`
uniform vec3 moonDirection, shellPosition, shellColor;
uniform float time, shellFlash;
uniform sampler2D noiseMap;
varying vec3 vWinterSkyDirection;
float field(vec2 p){return texture2D(noiseMap,p/256.).r;}
float bell(float x){return exp(-x*x);}

// A scalloped lower hem and slowly diverging rays. Both sheets are
// evaluated in sky coordinates, independent of the camera position.
vec3 curtains(float az,float h,float t,float phase){
  float u=az+h*(az*.82-.22)+.028*sin(az*8.3+t*.68+phase);
  float wave=sin(u*6.2+t+phase);
  float x=u+.017*sin(u*18.-t*.8+phase)+.013*sin(h*12.+t);
  float crest=.087+.038*wave+.014*sin(x*15.-t*1.35+phase)
              +.005*sin(x*31.+t*1.72)+phase*.013;
  float v=h-crest;
  float flow=x+t*.021;
  float body=field(vec2(flow*19.,t*.38+phase*8.));
  float rays=field(vec2(flow*162.+body*2.,t*1.1));
  float silk=field(vec2(flow*431.,t*.82+41.));
  float veil=(.48+body*.68)*(.45+rays*.57+silk*.26);
  float fade=exp(-max(0.,v)*(13.+body*12.))*smoothstep(-.016,.005,v);
  float hem=bell((v-.003)/.009)*.34+bell(v/.033)*.22;
  vec3 base=mix(vec3(.008,.313,.166),vec3(.02,.129,.256),
                smoothstep(-.68,.64,az+.22*sin(t+u*5.)));
  vec3 tip=mix(vec3(.025,.076,.26),vec3(.203,.041,.33),.5+.5*wave);
  vec3 light=mix(base,tip,smoothstep(.008,.099,v+phase*.012));
  float arc=.61+.39*sin(az*9.+phase+t*.48);
  return light*(fade*veil+hem*(.42+.58*veil))*arc;
}

// Broad maria and broken highlands, in the disc's own tangent plane.
float basin(vec2 p,vec2 c,vec2 radii){
  vec2 q=(p-c)/radii;
  return 1.-smoothstep(.42,1.28,dot(q,q));
}
vec3 moonFace(vec2 p,float r){
  float grain=field(p*23.)+.5*field(p*49.);
  vec2 q=p+.18*(vec2(field(p*5.),field(p*7.+3.))-.5)+.058*(grain-.75);
  float seas=basin(q,vec2(-.39,.31),vec2(.31,.36))
            +basin(q,vec2(-.61,-.09),vec2(.24,.28))
            +basin(q,vec2(.18,.37),vec2(.23,.18))
            +basin(q,vec2(.39,.12),vec2(.22,.19))
            +basin(q,vec2(.62,.42),vec2(.11,.12))
            +basin(q,vec2(.53,-.19),vec2(.17,.18));
  return mix(vec3(1.95,1.83,1.55),vec3(.64,.74,.85),min(1.,seas)*.88)
          *(.89+.15*grain)*(1.-.33*smoothstep(.64,1.05,r));
}
void main(){
  vec3 dir=normalize(vWinterSkyDirection);
  float az=atan(dir.x,-dir.z), h=dir.y;
  vec3 radiance=mix(vec3(.042,.077,.155),vec3(.007,.015,.048),smoothstep(-.06,.22,h));
  float r=length(dir-moonDirection)/.017;
  float aa=max(.018,fwidth(r)*.72);
  if(h>-.02&&h<.6){
    float t=time*.105;
    vec3 silk=curtains(az,h,t,0.)+.54*curtains(az,h,t*.67,3.8);
    radiance+=silk*smoothstep(-.02,.04,h)*(1.-smoothstep(.31,.6,h));
  }
  float haze=field(vec2(az*6.5-time*.042,h*41.+az*1.4));
  haze=smoothstep(.45,1.27,haze+.36*field(vec2(az*17.-time*.096,h*126.)));
  radiance+=vec3(.023,.026,.046)*haze;
  radiance+=vec3(.081,.128,.21)*(1.+haze)/(.85+r*r*.24)
            +vec3(.24,.25,.24)*bell(r/1.53);
  if(r<1.+aa){
    vec3 right=normalize(cross(moonDirection,vec3(0.,1.,0.)));
    vec3 up=cross(right,moonDirection);
    vec2 p=vec2(dot(dir,right),dot(dir,up))/.017;
    vec3 disk=moonFace(p,r)*(1.-haze*.22);
    radiance=mix(radiance,disk,1.-smoothstep(1.-aa,1.+aa,r));
  }
  if(shellFlash>.001){
    vec3 shellDirection=normalize(shellPosition-cameraPosition);
    float litHaze=pow(max(0.,dot(dir,shellDirection)),58.);
    radiance+=shellColor*(litHaze*shellFlash*.049);
  }
  gl_FragColor=vec4(radiance,1.);
  #include <colorspace_fragment>
}`
    });
    this.skyDome=new THREE.Mesh(new THREE.SphereGeometry(60,40,20),material);
    this.skyDome.name='winter-atmospheric-sky';
    this.skyDome.renderOrder=1000;
    this.skyDome.frustumCulled=false;
    this.scene.add(this.skyDome);
  }
  updateAtmosphere() {
    this.skyDome.position.copy(this.camera.position);
    this.stars.position.copy(this.camera.position);
    this.skyUniforms.time.value=this.elapsed||0;
    if(this.magicGain)this.magicGain.value=this.garlandMode===3?.18:1;
  }
  finishLocalLightMaterials() {
    const seen=new Set(),heightFog=this.heightFog,lights=this.shellLights;
    this.scene.traverse(object=>{
      if(!object.isMesh&&!object.isPoints)return;
      for(const material of Array.isArray(object.material)?object.material:[object.material]){
        if(material.userData.winterEmitterPatched||seen.has(material)||material.isShaderMaterial)continue;
        seen.add(material);material.userData.winterEmitterPatched=true;
        const prior=material.onBeforeCompile,priorKey=material.customProgramCacheKey();
        material.onBeforeCompile=function(shader,...args){
          prior.call(this,shader,...args);
          const ground=this.name==='snow-and-wet-asphalt';
          if(ground||this.userData.shellLit)lightWinterSurface(shader,lights,ground);
          if(this.isMeshStandardMaterial||this.isMeshPhysicalMaterial||this.isMeshLambertMaterial){
            const lighting=THREE.ShaderChunk.lights_pars_begin.replace('float lightDistance = length( lVector );','float lightDistance = sqrt(dot(lVector,lVector)+.09);');
            shader.fragmentShader=shader.fragmentShader.replace('#include <lights_pars_begin>',lighting);
            const areaCall='RE_Direct_RectArea( rectAreaLight, geometryPosition, geometryNormal, geometryViewDir, geometryClearcoatNormal, material, reflectedLight );';
            const pointStart='getPointLightInfo( pointLight, geometryPosition, directLight );';
            const direct='RE_Direct( directLight, geometryPosition, geometryNormal, geometryViewDir, geometryClearcoatNormal, material, reflectedLight );';
            const pointLighting=THREE.ShaderChunk.lights_fragment_begin
              .replace(pointStart,`if(any(notEqual(pointLight.color,vec3(0.0))) && (pointLight.distance<=0.0 ||
                dot(pointLight.position-geometryPosition,pointLight.position-geometryPosition)+.09 < pointLight.distance*pointLight.distance)){
                ${pointStart}`)
              .replace(direct,direct+'\n}');
            const areaLighting=pointLighting.replace(areaCall,`{
vec3 winterAreaDelta=rectAreaLight.position-geometryPosition;
float winterAreaDistance2=dot(winterAreaDelta,winterAreaDelta);
if(winterAreaDistance2<36.0){
  float winterAreaEdge=clamp(1.0-pow(winterAreaDistance2/36.0,2.0),0.0,1.0);
  rectAreaLight.color*=winterAreaEdge*winterAreaEdge;
  ${areaCall}
}
}`);
            shader.fragmentShader=shader.fragmentShader.replace('#include <lights_fragment_begin>',areaLighting);
          }
          if(this.fog!==false&&heightFog){
            shader.uniforms.winterGroundFog=heightFog;
            shader.vertexShader=shader.vertexShader.replace('#include <fog_pars_vertex>','#include <fog_pars_vertex>\n#ifdef USE_FOG\nvarying float vWinterHeightColumn;\n#endif');
            shader.vertexShader=shader.vertexShader.replace('#include <fog_vertex>',`#include <fog_vertex>
#ifdef USE_FOG
vec4 winterFogWorld=vec4(transformed,1.0);
#ifdef USE_BATCHING
winterFogWorld=batchingMatrix*winterFogWorld;
#endif
#ifdef USE_INSTANCING
winterFogWorld=instanceMatrix*winterFogWorld;
#endif
float winterWorldHeight=(modelMatrix*winterFogWorld).y;
// Height varies slowly across the existing dense terrain and character mesh.
// Integrate at vertices; retain per-pixel distance attenuation below.
float winterHeightDelta=(winterWorldHeight-cameraPosition.y)*.24;
float winterIntegral=abs(winterHeightDelta)<.001?1.0:(1.0-exp(-clamp(winterHeightDelta,-8.0,8.0)))/winterHeightDelta;
vWinterHeightColumn=exp(-max(-.5,cameraPosition.y)*.24)*winterIntegral;
#endif`);
            shader.fragmentShader=shader.fragmentShader.replace('#include <fog_pars_fragment>','#include <fog_pars_fragment>\n#ifdef USE_FOG\nvarying float vWinterHeightColumn;uniform float winterGroundFog;\n#endif');
            shader.fragmentShader=shader.fragmentShader.replace('#include <fog_fragment>',`#ifdef USE_FOG
#ifdef FOG_EXP2
float winterDistanceFog=1.0-exp(-fogDensity*fogDensity*vFogDepth*vFogDepth);
float winterLowFog=1.0-exp(-max(0.0,vFogDepth)*winterGroundFog*vWinterHeightColumn);
float fogFactor=1.0-(1.0-winterDistanceFog)*(1.0-winterLowFog);
#else
float fogFactor=smoothstep(fogNear,fogFar,vFogDepth);
#endif
gl_FragColor.rgb=mix(gl_FragColor.rgb,fogColor,clamp(fogFactor,0.0,1.0));
#endif`);
          }
        };
        const lighting=material.userData.shellLit?'-burst':'';
        material.customProgramCacheKey=()=>priorKey+'-winter-height-atmosphere-v3'+lighting;
      }
    });
  }
  batchStaticMeshes(roots,parent=this.scene) {
    // Unnamed, stationary decor can share a draw without altering its geometry.
    // Keep left/right halves separate for frustum culling on narrow screens.
    parent.updateWorldMatrix(true,true);
    const groups=new Map(),center=new THREE.Vector3(),inverse=parent.matrixWorld.clone().invert();
    const village=parent===this.scene;
    const stationary=new Set(['timber-window-sill','snow-on-window-sill','snow-roof-cap','timber-cabin-gable']);
    for(const root of roots)root.traverse(mesh=>{
      if(!mesh.isMesh||mesh.isInstancedMesh||(village&&mesh.name&&!stationary.has(mesh.name))||Array.isArray(mesh.material)||mesh.material.transparent)return;
      mesh.getWorldPosition(center);const key=mesh.material.uuid+':'+Number(mesh.castShadow)+':'+Number(mesh.receiveShadow)+':'+Number(village&&center.x>=0);
      if(!groups.has(key))groups.set(key,[]);groups.get(key).push(mesh);
    });
    if(village)this.villageBatchSavedDraws=0;
    for(const meshes of groups.values()){
      if(meshes.length<2)continue;
      const transformed=meshes.map(mesh=>mesh.geometry.clone().applyMatrix4(new THREE.Matrix4().multiplyMatrices(inverse,mesh.matrixWorld)));
      const total=transformed.reduce((sum,g)=>sum+g.attributes.position.count,0),geometry=new THREE.BufferGeometry();
      for(const name of ['position','normal','uv','color']){
        if(!transformed.every(g=>g.attributes[name]))continue;
        const size=transformed[0].attributes[name].itemSize,array=new Float32Array(total*size);let offset=0;
        for(const g of transformed){array.set(g.attributes[name].array,offset);offset+=g.attributes[name].array.length;}
        geometry.setAttribute(name,new THREE.BufferAttribute(array,size));
      }
      const indexCount=transformed.reduce((sum,g)=>sum+(g.index?.count??g.attributes.position.count),0);
      const indices=total>65535?new Uint32Array(indexCount):new Uint16Array(indexCount);
      let vertexOffset=0,indexOffset=0;
      for(const g of transformed){
        const vertices=g.attributes.position.count,count=g.index?.count??vertices;
        for(let i=0;i<count;i++)indices[indexOffset++]=vertexOffset+(g.index?g.index.getX(i):i);
        vertexOffset+=vertices;
      }
      geometry.setIndex(new THREE.BufferAttribute(indices,1));
      geometry.computeBoundingSphere();geometry.computeBoundingBox();const first=meshes[0],batch=new THREE.Mesh(geometry,first.material);batch.name=village?'village-static-batch':'gift-'+first.material.type;batch.userData.sourceMeshCount=meshes.length;batch.castShadow=first.castShadow;batch.receiveShadow=first.receiveShadow;parent.add(batch);
      for(const mesh of meshes){mesh.removeFromParent();mesh.geometry.dispose();}for(const g of transformed)g.dispose();if(village)this.villageBatchSavedDraws+=meshes.length-1;
    }
  }
  lightOccupiedWindows(material) {
    // The room number travels in UV.x through static batching. Draw shadows
    // in the glowing rear pane, behind the mullions, curtains and frosted glass.
    material.onBeforeCompile=shader=>{
      shader.uniforms.villageTime=this.skyUniforms.time;
      shader.vertexShader='varying vec2 roomUV;\n'+shader.vertexShader.replace('#include <uv_vertex>',
        '#include <uv_vertex>\nroomUV=uv;');
      shader.fragmentShader=`
varying vec2 roomUV;
uniform float villageTime;
float softOval(vec2 p, vec2 radius){
  vec2 q=p/radius;
  return 1.0-smoothstep(.66,1.29,dot(q,q));
}
float resident(vec2 uv, float phase, float id) {
  float dir=mod(id,2.0)<.5?1.0:-1.0;
  float time=villageTime*(.065+.008*mod(id,4.0))+phase;
  float progress=fract(time);
  // Enter, pause at the window, nod, then continue to the other side.
  float walk=.62*smoothstep(.04,.25,progress)+.38*smoothstep(.40,.59,progress);
  float x=.50+dir*(walk-.5)*1.91;
  vec2 p=uv-vec2(x,.61+.045*sin(id*11.0));
  p.x*=dir;
  if(abs(p.x)>.44)return 0.0;
  float rest=smoothstep(.18,.27,progress)*(1.0-smoothstep(.36,.46,progress));
  p.y-=.018*sin(68.0*time)*(1.0-rest)-.043*rest;
  vec2 head=p-vec2(.008+.027*rest,.0);
  float body=softOval(p+vec2(.026,.46),vec2(.197,.319));
  body=max(body,softOval(p+vec2(.016,.151),vec2(.061,.102)));
  body=max(body,softOval(head,vec2(.111,.144)));
  body=max(body,softOval(head-vec2(.103,-.012),vec2(.029,.024)));
  body=max(body,softOval(head-vec2(-.037,.07),vec2(.10,.088)));
  if(mod(id,3.0)<.5)body=max(body,softOval(head-vec2(-.119,.037),vec2(.062,.061)));
  vec2 arm=p-vec2(.134,-.344+.153*rest);
  arm.y-=arm.x*(.53+rest);
  body=max(body,softOval(arm,vec2(.105,.079)));
  return body;
}
`+shader.fragmentShader.replace('#include <emissivemap_fragment>',`#include <emissivemap_fragment>
float room=floor(roomUV.x*.5);
vec2 pane=vec2(roomUV.x-room*2.0,roomUV.y);
float shade=resident(pane,fract(room*.38197+.17),room);
float hearth=.97+.026*sin(villageTime*2.06+room*7.1)+.011*sin(villageTime*4.7+room);
totalEmissiveRadiance*=hearth*(.91+.22*pane.y)*(1.0-.91*shade);
diffuseColor.rgb*=1.0-.77*shade;
`);
    };
    material.customProgramCacheKey=()=> 'winter-window-residents-v1';
  }

  applyBranchWind(material,influence,attachment='') {
    const original=material.onBeforeCompile,key=material.customProgramCacheKey();
    const pivot=attachment==='glass'?'tieHeight':'.121';
    const branch=attachment?`
vec3 pivot=instanceMatrix[3].xyz+vec3(0.,${pivot},0.);
vec3 branch=(modelMatrix*vec4(pivot,1.)).xyz;`:
      'vec3 branch=(modelMatrix*mvPosition).xyz;';
    // Follow the same attachment point for shell, metalwork and shadow.
    // The slight lag of the glass is a rotation about the end of the tie.
    const swing=attachment?`
float tilt=breeze*(.14+.24*sin(.85*branch.x+.38*branch.z-groveTime*2.45+.56));
float c=cos(tilt),s=sin(tilt);
mvPosition.xy=pivot.xy+mat2(c,s,-s,c)*(mvPosition.xy-pivot.xy);`:'';
    const project=THREE.ShaderChunk.project_vertex.replace('mvPosition = modelViewMatrix * mvPosition;',`
${branch}
float flex=${influence};
float wave=sin(.85*branch.x+.38*branch.z-groveTime*2.45);
float flicker=sin(2.73*branch.x+branch.y*2.11-groveTime*4.1);
float breeze=flex*(.22+.21*groveWind.x);
${swing}
mvPosition.x+=breeze*(.093+.063*wave+.023*flicker);
mvPosition.y+=breeze*(.052*wave+.032*flicker);
mvPosition.z+=breeze*(.042*wave+.08*groveWind.y);
mvPosition = modelViewMatrix * mvPosition;`);
    material.onBeforeCompile=(shader,...args)=>{
      original.call(material,shader,...args);
      shader.uniforms.groveTime=this.skyUniforms.time;
      shader.uniforms.groveWind=this.chimneyWind;
      const attribute=attachment==='glass'?'attribute float tieHeight;\n':'';
      shader.vertexShader=attribute+'uniform float groveTime; uniform vec2 groveWind;\n'
        +shader.vertexShader.replace('#include <project_vertex>',project);
    };
    material.customProgramCacheKey=()=>key+'-winter-boughs-'+influence+attachment;
  }
  makeBranchWind() {
    // Shared world-space displacement keeps deposits and needles together.
    // The roots stay still. Near branches flex more than the main crown.
    const active=new Set();
    this.scene.traverse(o=>{
      const n=o.name||'';
      const crown=n.startsWith('fir-volumetric-sprays-');
      const foreground=this.foregroundBoughs.includes(o);
      const forest=/^(spruce-needle-sprays|snow-resting-on-branches|distant-spruce-ridge|snow-on-distant-spruces|courtyard-firs|valley-firs)$/.test(n);
      if(!crown&&!foreground&&!forest)return;
      if(foreground)o.material=o.material.clone();
      const m=o.material;
      if(active.has(m))return;
      active.add(m);
      const influence=foreground?'smoothstep(0.,4.7,10.-abs(branch.x))':
        crown?CROWN_FLEX:'smoothstep(.0,5.5,branch.y)';
      this.applyBranchWind(m,influence);
    });
  }

  makeSpindrift() {
    // One draw for long, low ribbons of blowing powder. Each vertex reads
    // the same changing snow height used by falling particles and footprints.
    const pos=[],seeds=[],index=[],count=this.host.clientWidth<700?26:42;
    for(let i=0;i<count;i++){
      const phase=hash2(i+13,8),depth=-8.4+13.85*hash2(i,21),size=hash2(11,i);
      for(let j=0;j<=14;j++)for(let row=0;row<3;row++){
        const k=pos.length/3;
        pos.push(j/14,row*.5,0);seeds.push(phase,depth,size);
        if(j&&row)index.push(k-4,k-1,k,k-4,k,k-3);
      }
    }
    const g=new THREE.BufferGeometry();
    g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));
    g.setAttribute('stream',new THREE.Float32BufferAttribute(seeds,3));
    g.setIndex(index);
    const mask=makeChimneyMask();
    const mat=new THREE.ShaderMaterial({
      transparent:true,depthWrite:false,side:THREE.DoubleSide,forceSinglePass:true,
      uniforms:{t:this.snowTime,gust:this.snowGust,drift:this.snowDrift,extent:this.snowExtentUniform,
        field:{value:this.weatherGround.texture},mist:{value:mask}},
      vertexShader:`
uniform sampler2D field;
uniform float t,extent,gust;
uniform vec2 drift;
attribute vec3 stream;
varying vec2 vStream;
varying float density;
float surface(vec2 p){
  vec2 grid=vec2((p.x/extent+1.0)*36.0,2.0*(p.y+12.0));
  vec2 uv=(floor(grid)+.5)/vec2(73.,49.),d=1./vec2(73.,49.),f=fract(grid);
  return mix(mix(texture2D(field,uv).r,texture2D(field,uv+vec2(d.x,0.)).r,f.x),
             mix(texture2D(field,uv+vec2(0.,d.y)).r,texture2D(field,uv+d).r,f.x),f.y);
}
void main(){
  vStream=position.xy;
  float u=position.x, v=position.y;
  float center=mod(stream.x*extent*2.+drift.x,2.*extent)-extent;
  float x=center+(u-.5)*(2.9+3.6*stream.z);
  float z=stream.y+.18*sin(4.*u+stream.x*23.+t*.75)+.32*v;
  float pulse=.5+.5*sin(1.73*t+stream.x*96.+u*3.);
  float rise=.041+.066*pulse+.024*sin(u*7.+t*1.2+stream.y);
  float y=surface(vec2(x,z))+rise+v*(.075+.27*gust)*(.68+pulse*.52)-.031;
  density=(.065+.28*gust)*(.45+.55*pulse)*(1.-smoothstep(.7,1.,abs(center)/extent));
  gl_Position=projectionMatrix*modelViewMatrix*vec4(x,y,z,1.);
}`,
      fragmentShader:`
uniform sampler2D mist;
varying vec2 vStream;
varying float density;
void main(){
  float alpha=texture2D(mist,vStream).a*density;
  gl_FragColor=vec4(vec3(.69,.82,1.),alpha);
  #include <colorspace_fragment>
}`
    });
    this.spindrift=new THREE.Mesh(g,mat);this.spindrift.name='low-snow-streamers';
    this.spindrift.frustumCulled=false;this.scene.add(this.spindrift);
  }


  makeChimneySmoke() {
    // All six chimneys share one cloud of points. The GPU advects each puff
    // from its actual flue, leaving the position and phase buffers static.
    const puffsPerChimney = 33;
    const origins = [];
    const puffSeeds = [];
    for (const [index, emitter] of this.smokeEmitters.entries()) {
      for (let i = 0; i < puffsPerChimney; i++) {
        const a = hash2(index + 23, i + 31);
        const b = hash2(index + 47, i + 17);
        origins.push(emitter.x, emitter.y, emitter.z);
        puffSeeds.push((i + a * .34) / puffsPerChimney, index * 1.73, b);
      }
    }
    const geometry = new THREE.BufferGeometry();
    geometry.setAttribute('position', new THREE.Float32BufferAttribute(origins, 3));
    geometry.setAttribute('winterPuff', new THREE.Float32BufferAttribute(puffSeeds, 3));
    this.chimneyWind = {value: new THREE.Vector2(1.45, .12)};
    const material = new THREE.PointsMaterial({
      map: makeChimneyMask(), color: 0xc4d5eb, size: 3.16,
      transparent: true, opacity: .146, depthWrite: false,
    });
    material.onBeforeCompile = shader => {
      shader.uniforms.winterSmokeTime = this.skyUniforms.time;
      shader.uniforms.winterChimneyWind = this.chimneyWind;
      shader.vertexShader = `
uniform float winterSmokeTime;
uniform vec2 winterChimneyWind;
attribute vec3 winterPuff;
varying vec3 vWinterSmoke;
` + shader.vertexShader
        .replace('#include <begin_vertex>', `#include <begin_vertex>
// Phase propagates up each flue. Old smoke lags the fresh updraught.
float seed=winterPuff.y;
float age=fract(winterPuff.x+winterSmokeTime*(.134+.018*sin(seed)));
float rise=age*(1.51-.51*age);
float pulse=seed+winterSmokeTime*1.32-age*8.55;
float curl=pulse+age*3.7+2.8*winterPuff.z;
float spread=.042+age*(.31+.22*winterPuff.z);
float eddy=sin(pulse+.71*sin(pulse*1.64));
vec2 drift=winterChimneyWind*age*age*(1.13+.17*sin(seed));
transformed.xz+=drift+vec2(.39*eddy,.24*cos(pulse))*age+spread*vec2(cos(curl),.83*sin(curl));
transformed.y+=rise*(3.18+.33*sin(seed))+.17*age*eddy;
float fade=smoothstep(0.,.055,age)*(1.-smoothstep(.17,1.,age))*(.92+.22*cos(pulse));
vWinterSmoke = vec3(cos(curl), sin(curl), fade * (1.0 - .22 * winterPuff.z));
`)
        .replace('gl_PointSize = size;', 'gl_PointSize = size * mix(.132, 1.19, rise) * mix(.91, 1.09, winterPuff.z);');
      const sample = THREE.ShaderChunk.map_particle_fragment.replaceAll('gl_PointCoord', 'winterSmokeUV(gl_PointCoord)');
      shader.fragmentShader = `
varying vec3 vWinterSmoke;
vec2 winterSmokeUV(vec2 uv) {
  vec2 centered = uv - .5;
  vec2 rotation = vWinterSmoke.xy;
  return vec2(dot(centered, rotation), dot(centered, vec2(-rotation.y, rotation.x))) + .5;
}
` + shader.fragmentShader.replace('#include <map_particle_fragment>', sample + '\ndiffuseColor.a *= vWinterSmoke.z;');
    };
    material.customProgramCacheKey = () => 'nytree-chimney-plumes-v3';
    this.chimneySmoke = new THREE.Points(geometry, material);
    this.chimneySmoke.name = 'advection-chimney-plumes';
    this.chimneySmoke.frustumCulled = false;
    this.scene.add(this.chimneySmoke);
  }

  makeTree() {
    const bark = new THREE.Mesh(new THREE.CylinderGeometry(.19,.31,1.55,10), new THREE.MeshStandardMaterial({ color: 0x68421e, roughness: .91 })); bark.position.y = .73; bark.castShadow = true; this.tree.add(bark);
    const wirePath=this.makeLights();
    const atlas=makeFirAtlas();
    const needles=makeShootMaterial(atlas,this.firUniforms,this.skyUniforms);
    const foliage=makeFirInterior(atlas);
    const tiers=6,height=6.55;
    this.canopyLayers=[];this.glyphLayers=[];
    const decorations=[];
    this.canopyRadiusAt=y=>{
      const level=clamp(Math.floor((y-.25)/.96),0,tiers-1);
      const local=y-.25-level*.96;
      return Math.max(.035,2.42*(1-level/tiers)+.12-local*(level===5?.335:.46));
    };
    for(let i=0;i<tiers;i++){
      const r=2.42*(1-i/tiers)+.12,layer=new THREE.Group();
      layer.position.y=.25+i*.96;
      const ornaments=this.planOrnaments(i,r,layer.position.y,wirePath);
      decorations.push(ornaments);
      const geometry=new THREE.ConeGeometry(r,1.6,48,10);
      geometry.translate(0,.8,0);
      const p=geometry.attributes.position,colors=new Float32Array(p.count*3),tint=new THREE.Color();
      for(let j=0;j<p.count;j++){
        const x=p.getX(j),y=p.getY(j),z=p.getZ(j),a=Math.atan2(z,x),edge=1-y/1.6;
        const ripple=1+.046*Math.sin(a*9+i*1.7)+.025*Math.cos(a*17-y*6+i);
        const profile=(.9+.38*(1-edge))*ripple;
        p.setXYZ(j,x*profile,y+.068*Math.sin(a*11+i)*edge,z*profile);
        const shade=.47+.12*edge+.08*Math.sin(a*5-y*9);
        tint.setRGB(shade*.75,shade,shade*.95).toArray(colors,j*3);
      }
      geometry.setAttribute('color',new THREE.BufferAttribute(colors,3));
      geometry.computeVertexNormals();
      const core=new THREE.Mesh(geometry,foliage);
      core.castShadow=true;
      core.receiveShadow=true;
      layer.add(core);

      const count=Math.round([248,216,180,148,112,80][i]*(this.host.clientWidth<700?.70:1));
      const total=count+ornaments.length;
      const shoot=makeCrownShoot();
      const sprays=new THREE.InstancedMesh(shoot,needles,total);
      const dummy=new THREE.Object3D(),shade=new THREE.Color();
      sprays.name='fir-volumetric-sprays-'+i;
      const nearby=new Float32Array(total*4),point=new THREE.Vector3();
      // Test the three outer tips against nearby ornaments at build time.
      // Set back crowded sprays without moving the dedicated hanging stems.
      const limits=ornaments.slice();
      if(i>0)for(const p of decorations[i-1]){
        if(p.y+p.height>.56)limits.push({...p,y:p.y-.96});
      }
      const addShoot=(n,tile)=>{
        if(n<count){
          let inset=0;
          for(let k=-1;k<=1;k++){
            point.set(.113*k,.022,k===0?.261:.151).multiply(dummy.scale)
              .applyQuaternion(dummy.quaternion).add(dummy.position);
            for(const p of limits){
              if(Math.abs(p.y-point.y)>p.height+.055)continue;
              const dx=p.x-point.x,dz=p.z-point.z;
              const min=p.width+.081;
              const gap=dx*dx+dz*dz;
              if(gap<min*min)inset=Math.max(inset,min-Math.sqrt(gap));
            }
          }
          if(inset>0){
            const r=Math.hypot(dummy.position.x,dummy.position.z);
            const factor=Math.max(.56,1.-inset/r);
            dummy.position.x*=factor;
            dummy.position.z*=factor;
          }
        }
        dummy.updateMatrix();
        sprays.setMatrixAt(n,dummy.matrix);
        sprays.setColorAt(n,shade);
        point.set(0,.01,.101).applyMatrix4(dummy.matrix);
        nearestTreeLamps(this.bulbData,point.x,point.y+layer.position.y,point.z,nearby,n*4,3);
        nearby[n*4+3]=tile;
      };
      for(let n=0;n<count;n++){
        const a=n*2.399963+i*.71,lobe=Math.sin(a*11+i);
        const u=hash2(n+i*431,73);
        const y=.095+u*(i===5?1.31:.887)+lobe*.062;
        const span=.71+.29*r/2.54;
        const scale=(1.03+.49*hash2(n+91,i+11))*span*(i===5?1-u*.58:1);
        const reach=Math.max(.025,r*.937-y*(i===5?.335:.442)+span*(lobe*.072+.065*Math.cos(7*a+i)));
        dummy.position.set(Math.cos(a)*reach,y,Math.sin(a)*reach);
        dummy.rotation.set(.26+.53*hash2(n,11)+.13*lobe,Math.PI/2-a+.21*Math.sin(n),.31*Math.sin(n*1.7),'YXZ');
        dummy.scale.set(scale*1.16,scale,scale);
        const brightness=.78+.51*hash2(n+39,i+9)+.135*lobe;
        const pocket=.5+.5*Math.sin(a*5+i*1.19);
        const frosted=hash2(n+41,i+18)>.69-.24*pocket&&y<1.17;
        shade.setRGB(brightness*.92,brightness,brightness*(.89+.31*u));
        const tile=(frosted?2:0)+(hash2(n,16+i)>.54?1:0);
        addShoot(n,tile);
      }
      // A load-bearing bough for each tie. Its local tip sits at the
      // top of the thread, in the same tier space during the reveal.
      const tip=new THREE.Vector3();
      ornaments.forEach((p,j)=>{
        const length=1.28+.32*r/2.54;
        dummy.rotation.set(.32,Math.PI/2-p.angle,0,'YXZ');
        dummy.scale.set(1.04,1,length);
        tip.set(0,.032,.27).multiply(dummy.scale).applyQuaternion(dummy.quaternion);
        dummy.position.set(p.x,p.y+p.height+.121,p.z).sub(tip);
        shade.setRGB(.91,1.06,1.05);
        addShoot(count+j,j%3);
      });
      // One draw for all shoots in the tier, snow included.
      shoot.setAttribute('shootLights',new THREE.InstancedBufferAttribute(nearby,4));
      sprays.receiveShadow=false;
      layer.add(sprays);
      layer.scale.y=.001;this.tree.add(layer);this.canopyLayers.push(layer);
    }
    this.makeTreeGlyphLayers(height, tiers);
    this.makeOrnaments(decorations); this.makeStar();
    // Let opaque foreground surfaces reject hidden fragments before shading the forest.
    this.tree.traverse(o=>{if(o.isMesh && !o.material.transparent)o.renderOrder=-1;});
    this.tree.scale.setScalar(.88);
  }
  makeTreeGlyphLayers(height, tiers) {
    const characters = ['#','+','x','*','o'];
    const atlas = makeTreeGlyphAtlas(characters);
    const material = new THREE.MeshBasicMaterial({
      map: atlas, alphaTest: .31, side: THREE.DoubleSide, color:0x9caea3,
    });
    material.onBeforeCompile = shader => {
      shader.vertexShader = 'attribute vec2 winterGlyphCell;\n' + shader.vertexShader
        .replace('#include <uv_vertex>', '#include <uv_vertex>\nvMapUv = (vMapUv + winterGlyphCell) * vec2(.25,.5);');
    };
    material.customProgramCacheKey = () => 'nytree-fir-glyph-atlas-v1';
    const layers = Array.from({length: tiers}, () => []);
    for (let i = 0; i < 5600; i++) {
      const y = rand(.35, 6.72);
      const angle = rand(0, Math.PI * 2);
      const radius = this.canopyRadiusAt(y);
      const radial = radius * (Math.random() < .84 ? rand(.99,1.075) : Math.sqrt(Math.random()) * .88);
      const cell = Math.random() < .62 ? 0 : Math.floor(Math.random() * characters.length);
      const level = clamp(Math.floor(y / height * tiers), 0, tiers-1);
      layers[level].push({x: Math.cos(angle)*radial, y, z: Math.sin(angle)*radial + rand(-.025,.025), angle, cell});
    }
    const dummy = new THREE.Object3D();
    const color = new THREE.Color();
    for (const [level, list] of layers.entries()) {
      const layer = new THREE.Group();
      layer.position.y = level * height / tiers;
      const geometry = new THREE.PlaneGeometry(1,1);
      const cells = new Float32Array(list.length * 2);
      const mesh = new THREE.InstancedMesh(geometry, material, list.length);
      mesh.name = 'fir-glyph-atlas-tier-' + level;
      list.forEach((p, i) => {
        dummy.position.set(p.x,p.y-layer.position.y,p.z);
        dummy.scale.setScalar(rand(.105,.164));
        dummy.rotation.set(0, Math.PI/2-p.angle, rand(-.3,.3));
        dummy.updateMatrix();
        mesh.setMatrixAt(i,dummy.matrix);
        const tint = Math.random();
        color.setHSL(.396+tint*.054,.47,.12+tint*.115);
        mesh.setColorAt(i,color);
        cells[i*2] = p.cell % 4;
        cells[i*2+1] = 1 - Math.floor(p.cell/4);
      });
      geometry.setAttribute('winterGlyphCell',new THREE.InstancedBufferAttribute(cells,2));
      mesh.receiveShadow = true;
      layer.add(mesh);
      layer.scale.y = .001;
      this.tree.add(layer);
      this.glyphLayers.push(layer);
    }
  }

  makeLights() {
    const turns=7.65,segments=520,radialSegments=4,path=[];
    for(let j=0;j<=segments;j++){
      const t=j/segments,angle=t*turns*Math.PI*2-Math.PI/2;
      const y=.52+t*5.98+.106*Math.sin(angle*1.94-.36)*Math.sin(t*Math.PI);
      const radius=.132+2.431*(1-t)+.058*Math.sin(t*Math.PI)+.058*Math.sin(angle*5.0+.72)*Math.sin(t*Math.PI);
      path.push(new THREE.Vector3(Math.cos(angle)*radius,y,Math.sin(angle)*radius));
    }
    const curve=new THREE.CatmullRomCurve3(path),wire=new THREE.Mesh(new THREE.TubeGeometry(curve,segments,.0058,radialSegments,false),new THREE.MeshStandardMaterial({color:0x315d3b,roughness:.72,metalness:.12}));
    wire.geometry.setDrawRange(0,0);this.tree.add(wire);this.garlandWire=wire;this.garlandSegments=segments;this.garlandIndicesPerSegment=radialSegments*6;
    const count=210,dummy=new THREE.Object3D(),tangent=new THREE.Vector3(),up=new THREE.Vector3(0,1,0);this.bulbData=[];
    const bulbMat=makeFairyLampMaterial();
    this.bulbs=new THREE.InstancedMesh(new THREE.SphereGeometry(1,12,8),bulbMat,count);this.bulbs.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
    this.bulbSockets=new THREE.InstancedMesh(new THREE.CylinderGeometry(.019,.014,.047,8).translate(0,-.041,0),new THREE.MeshStandardMaterial({color:0x314635,roughness:.45,metalness:.44}),count);this.bulbSockets.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
    // Arc-length spacing prevents a solid mass of lamps on the narrow tip.
    curve.arcLengthDivisions=segments*2;
    const axis=new THREE.Vector3();
    const hues=[.024,.966,.109,.510,.603,.078,.846,.004,.446,.113,.62,.948];
    for(let i=0;i<count;i++){
      const u=i/(count-1),p=curve.getPointAt(u);
      curve.getTangentAt(u,tangent);
      // Sockets touch the cord. Vary their tilt without twisting along it.
      axis.set(p.x,0,p.z).normalize();
      axis.y=1.42*hash2(i,17)-1.;
      axis.addScaledVector(tangent,-axis.dot(tangent)).normalize();
      const q=new THREE.Quaternion().setFromUnitVectors(up,axis);
      p.addScaledVector(axis,.061);
      const size=(.034+.008*hash2(i,82))*(1-.18*p.y/6.5);
      const b={x:p.x,y:p.y,z:p.z,hue:hues[i%hues.length],size,q};
      this.bulbData.push(b);
      dummy.position.copy(p);dummy.quaternion.copy(q);dummy.scale.setScalar(.001);dummy.updateMatrix();this.bulbs.setMatrixAt(i,dummy.matrix);this.bulbSockets.setMatrixAt(i,dummy.matrix);this.bulbs.setColorAt(i,new THREE.Color(0,0,0));
    }
    this.tree.add(this.bulbs,this.bulbSockets);this.bulbMaterial=bulbMat;this.bulbsRevealed=false;
    this.treeLamps=makeGarlandTable(this.bulbData);
    this.firUniforms={firLamps:{value:this.treeLamps},firWorld:{value:this.tree.matrixWorld}};
    // Only the two low branches need longer-range light to reach the gifts,
    // snow and passing figures. Needles and ornaments use their local lamps.
    this.garlandSpills=[];
    for(const x of [-1.25,1.25]){
      const nearest=[0];
      nearestTreeLamps(this.bulbData,x,.89,1.87,nearest,0,1);
      const index=nearest[0],b=this.bulbData[index];
      const light=new THREE.PointLight(0xffffff,0,3.8,2);
      light.position.set(b.x,b.y,b.z);
      this.tree.add(light);
      this.garlandSpills.push({light,index});
    }
    this.makeBulbGlints();
    return path;
  }
  makeBulbGlints() {
    // Reuse the lamps' transforms and smoothed colours, including blackout.
    // Small quads cover only the immediate vicinity of each filament.
    const material=new THREE.ShaderMaterial({
      uniforms:{time:this.skyUniforms.time},
      transparent:true,blending:THREE.AdditiveBlending,depthWrite:false,
      vertexShader:`
        uniform float time;
        varying vec2 uvLight;
        varying vec3 energy;
        varying float spark;
        void main(){
          vec4 center=modelViewMatrix*instanceMatrix*vec4(0.,0.,0.,1.);
          float radius=length((modelViewMatrix*instanceMatrix)[0].xyz);
          float angle=sin(instanceMatrix[3].x*31.)*.48;
          uvLight=mat2(cos(angle),sin(angle),-sin(angle),cos(angle))*position.xy*2.;
          vec3 light=max(instanceColor-vec3(.035),vec3(0.));
          spark=pow(max(0.,sin(instanceMatrix[3].y*63.+time*1.39)),24.);
          energy=light;
          center.xy+=position.xy*radius*9.5;
          center.z+=radius*1.09;
          gl_Position=projectionMatrix*center;
        }`,
      fragmentShader:`
        varying vec2 uvLight;
        varying vec3 energy;
        varying float spark;
        void main(){
          vec2 uv=abs(uvLight);
          float r=dot(uv,uv);
          float star=exp(-min(uv.x,uv.y)*27.)*max(0.,1.-sqrt(r));
          float soft=.126*exp(-r*7.9)+.025*exp(-r*4.4);
          gl_FragColor=vec4(energy,soft+spark*star*.37);
        }`
    });
    const glints=new THREE.InstancedMesh(new THREE.PlaneGeometry(1,1),material,this.bulbs.count);
    glints.name='garland-filament-glints';
    glints.instanceMatrix=this.bulbs.instanceMatrix;
    glints.instanceColor=this.bulbs.instanceColor;
    glints.frustumCulled=false;
    this.tree.add(glints);
  }
  updateGarland(t,dt=1/60) {
    this.updateVillageGarlands(t);
    // Fixed colours and blackout settle after the short interpolation.
    const fixed = this.garlandMode === 2 || this.garlandMode === 3;
    if (this.fixedModeTime === undefined || this.lastTreeMode !== this.garlandMode) {
      this.lastTreeMode = this.garlandMode;
      this.fixedModeTime = 0;
    }
    if (fixed && this.bulbsRevealed && this.fixedModeTime > 3.6) return;
    if (this.bulbsRevealed) this.fixedModeTime += dt;
    if(!this.bulbsRevealed){
      const front=clamp(((t/.48)-.52)/5.98,0,1);this.garlandWire.geometry.setDrawRange(0,Math.floor(front*this.garlandSegments)*this.garlandIndicesPerSegment);
    }
    const dummy=this.bulbDummy,color=this.blinkColor,mode=this.garlandMode||0,previous=this.bulbPreviousColor||(this.bulbPreviousColor=new THREE.Color()),colorBlend=1-Math.exp(-dt*7);
    const field=this.treeLamps.image.data,first=this.bulbData.length*4;
    for(let i=0;i<this.bulbData.length;i++){
      const b=this.bulbData[i], reveal=this.bulbsRevealed ? 1 : smoothstep(0,1,(t-b.y*.48)/.35);
      if(!this.bulbsRevealed){dummy.position.set(b.x,b.y,b.z);dummy.quaternion.copy(b.q);dummy.scale.set(b.size*reveal,b.size*1.30*reveal,b.size*reveal);dummy.updateMatrix();this.bulbs.setMatrixAt(i,dummy.matrix);dummy.scale.setScalar(reveal);dummy.updateMatrix();this.bulbSockets.setMatrixAt(i,dummy.matrix);}
      if(mode===3)color.setRGB(.012,.018,.014);
      else if(mode===1)color.setRGB(1,.67,.3).multiplyScalar((1.52+.06*Math.sin(t*1.2-i*.04))*reveal);
      else if(mode===2)color.setHSL(b.hue,.85,.52).multiplyScalar(1.65*reveal);
      else {
        const pulse=.5+.5*Math.sin(t*1.6-i*.27);
        const hue=(b.hue+.028*Math.sin(t*.33-i*.32)+1)%1;
        color.setHSL(hue,.93,.49+.048*pulse).multiplyScalar((1.38+1.78*pulse)*reveal);
      }
      this.bulbs.getColorAt(i,previous);previous.lerp(color,colorBlend);this.bulbs.setColorAt(i,previous);
      const offset=first+4*i;
      field[offset]=Math.max(0,previous.r-.02);
      field[offset+1]=Math.max(0,previous.g-.02);
      field[offset+2]=Math.max(0,previous.b-.02);
    }
    if(!this.bulbsRevealed){this.bulbs.instanceMatrix.needsUpdate=true;this.bulbSockets.instanceMatrix.needsUpdate=true;if(t>3.6){this.bulbsRevealed=true;this.garlandWire.geometry.setDrawRange(0,Infinity);this.bulbs.computeBoundingSphere();this.bulbSockets.computeBoundingSphere();}}
    this.bulbs.instanceColor.needsUpdate=true;
    this.treeLamps.needsUpdate=true;
    const blend=1-Math.exp(-dt*3);
    for(const spill of this.garlandSpills){
      this.bulbs.getColorAt(spill.index,color);
      const peak=Math.max(color.r,color.g,color.b,.001);
      const intensity=mode===3?0:.68*Math.min(1,peak/1.8);
      color.multiplyScalar(1/peak);
      spill.light.color.lerp(color,blend);
      spill.light.intensity+=(intensity-spill.light.intensity)*blend;
    }
  }
  planOrnaments(level,radius,base,wirePath) {
    // Stratified around the full circumference. Test several hang points
    // per sector against the actual wire, including between its lamps.
    const count=[21,18,16,13,10,6][level], result=[];
    const turn=Math.PI*2/count;
    for(let i=0;i<count;i++){
      const drop=(i+level*3)%4===1;
      const size=(.127+.03*hash2(i,level+67))*(1-.062*level);
      const width=size*(drop?.74:1),height=size*(drop?1.39:1);
      const preferred=.145+.716*hash2(i+level*38,513);
      let best=-Infinity, pick;
      for(let j=0;j<19;j++){
        const angle=(i+.28+.41*level+.49*(hash2(i*59+j,level+4)-.5))*turn;
        const y=.14+.0395*j;
        const radiusHere=radius+.21-y*(level===5?.35:.426);
        const x=radiusHere*Math.cos(angle),z=radiusHere*Math.sin(angle);
        let distance=Infinity;
        for(const p of wirePath){
          const dy=p.y-(base+y);
          if(Math.abs(dy)>.52)continue;
          distance=Math.min(distance,(p.x-x)**2+dy*dy+(p.z-z)**2);
        }
        const clearance=Math.sqrt(distance)-height;
        // Leave room for tilted sockets, the glass radius and the swing.
        const score=Math.min(.17,clearance)-.51*Math.abs(preferred-y)
          -Math.max(0,.153-clearance)*10;
        if(score>best){
          best=score;
          pick={x,y,z,angle,width,height,drop,style:drop?2:(i+level)%2};
        }
      }
      result.push(pick);
    }
    return result;
  }

  makeOrnaments(placements) {
    const glass=new THREE.MeshPhysicalMaterial({
      metalness:.34,roughness:.19,clearcoat:.87,clearcoatRoughness:.14,envMapIntensity:1.32
    });
    decorateBaubleMaterial(glass,{...this.firUniforms,...this.shellLights});
    const brass=new THREE.MeshStandardMaterial({
      color:0xffcb70,metalness:.69,roughness:.27,emissive:0x61360b,emissiveIntensity:.42
    });
    const depth=new THREE.MeshDepthMaterial({depthPacking:THREE.RGBADepthPacking});
    this.applyBranchWind(glass,CROWN_FLEX,'glass');
    this.applyBranchWind(depth,CROWN_FLEX,'glass');
    this.applyBranchWind(brass,CROWN_FLEX,'cap');
    function disposeDepth(){glass.removeEventListener('dispose',disposeDepth);depth.dispose();}
    glass.addEventListener('dispose',disposeDepth);
    // The crimped ferrule and its fine gold thread share one lathe.
    const profile=[[0,-.013],[.041,-.013],[.043,.001],[.037,.008],
      [.036,.031],[.04,.034],[.039,.042],[.017,.047],[.006,.052],[.005,.126],[0,.126]];
    const fitting=new THREE.LatheGeometry(profile.map(p=>new THREE.Vector2(...p)),10);
    const palette=[0xff3244,0xffbc38,0x2175ef,0xe81747,0xffdd85,0x9861eb,
      0xff4043,0x19bfbc,0xf5bd4a,0xeaefff,0xce193c,0x398cec,0xffb634];
    const dummy=new THREE.Object3D(),color=new THREE.Color();
    this.canopyLayers.forEach((layer,level)=>{
      const list=placements[level];
      const caps=new THREE.InstancedMesh(fitting,brass,list.length);
      caps.name='fir-ornament-ties-'+level;
      const groups=[[],[]];
      list.forEach((p,i)=>{
        dummy.position.set(p.x,p.y+p.height,p.z);
        dummy.scale.set(p.width*7.6,1,p.width*7.6);
        dummy.updateMatrix();
        caps.setMatrixAt(i,dummy.matrix);
        p.paint=palette[(i*7+level*4)%palette.length];
        groups[Number(p.drop)].push(p);
      });
      layer.add(caps);
      groups.forEach((parts,drop)=>{
        const geometry=new THREE.SphereGeometry(1,drop?32:20,14);
        if(drop){
          // A fluted blown-glass pendant with a long tapered lower end.
          const coords=geometry.attributes.position;
          for(let j=0;j<coords.count;j++){
            const x=coords.getX(j),y=coords.getY(j),z=coords.getZ(j);
            const taper=(1.+.32*y-.29*y*y)*(1.+.072*Math.cos(8*Math.atan2(z,x)));
            coords.setXYZ(j,x*taper,y,z*taper);
          }
          geometry.computeVertexNormals();
        }
        const style=new Float32Array(parts.length*2),lamps=new Float32Array(parts.length*4);
        const jewels=new THREE.InstancedMesh(geometry,glass,parts.length);
        jewels.name=(drop?'fir-fluted-pendants-':'fir-painted-glass-')+level;
        parts.forEach((p,i)=>{
          dummy.position.set(p.x,p.y,p.z);
          dummy.scale.set(p.width,p.height,p.width);
          dummy.rotation.y=-p.angle;
          dummy.updateMatrix();
          jewels.setMatrixAt(i,dummy.matrix);
          jewels.setColorAt(i,color.setHex(p.paint));
          nearestTreeLamps(this.bulbData,p.x,p.y+layer.position.y,p.z,lamps,i*4,4);
          style[2*i]=p.style;
          style[2*i+1]=p.angle;
        });
        geometry.setAttribute('glassLamps',new THREE.InstancedBufferAttribute(lamps,4));
        geometry.setAttribute('ornamentStyle',new THREE.InstancedBufferAttribute(style,2));
        const ties=Float32Array.from(parts,p=>p.height+.121);
        geometry.setAttribute('tieHeight',new THREE.InstancedBufferAttribute(ties,1));
        jewels.customDepthMaterial=depth;
        jewels.castShadow=true;
        jewels.receiveShadow=true;
        layer.add(jewels);
      });
    });
  }
  makeStar() {
    const star = new THREE.Group();
    star.name='faceted-tree-topper';
    star.position.set(0,6.819,0);
    star.visible=false;

    const brass = new THREE.MeshPhysicalMaterial({
      color:0xffcd80,vertexColors:true,metalness:.82,roughness:.29,
      clearcoat:.46,envMapIntensity:1.78,emissive:0xc07924,emissiveIntensity:.27,
    });
    this.starBrass = brass;
    const jewel = new THREE.Mesh(makeTreeTopperGeometry(),[brass,makeTopperCrystalMaterial()]);
    jewel.name='double-sided-cut-star';
    jewel.castShadow=true;
    star.add(jewel);

    const collarProfile = [
      [.001,-.57],[.081,-.57],[.090,-.55],[.090,-.523],[.071,-.514],
      [.059,-.43],[.065,-.42],[.065,-.396],[.048,-.386],[.039,-.182],[.001,-.182],
    ].map(([radius,y])=>new THREE.Vector2(radius,y));
    const collarMaterial = brass.clone();
    collarMaterial.vertexColors=false;
    const collar = new THREE.Mesh(new THREE.LatheGeometry(collarProfile,16),collarMaterial);
    collar.name='topper-branch-mount';
    star.add(collar);

    const light=new THREE.PointLight(0xffd298,0,2.7,2);
    light.position.set(0,6.49,.095);
    this.tree.add(star,light);
    this.star=star;
    this.starLight=light;
  }
  updateStar(t) {
    const reveal=smoothstep(3.25,4.05,t);
    this.star.visible=reveal>0;
    this.star.scale.setScalar(Math.max(.001,reveal));
    this.star.rotation.set(.028*Math.sin(t*.43),.36*Math.sin(t*.67)+.08,.025*Math.sin(t*.51));
    const glint = Math.pow(Math.max(0, Math.cos(t*1.34+.3)), 18);
    this.starLight.intensity=reveal*(.52+.22*glint);
    this.starBrass.emissiveIntensity=.63+.52*glint;
  }
  makeGifts() {
    const sets=[{a:-72,r:2.72,s:[.78,.72,.68]},{a:-43,r:2.72,s:[.94,.84,.74]},{a:-15,r:2.77,s:[.75,.65,.66]},{a:15,r:2.77,s:[1.02,.82,.78]},{a:43,r:2.72,s:[.84,.72,.7]},{a:72,r:2.72,s:[.92,.86,.76]}];
    this.gifts=[];
    const ribbons = [0xf3ce7c,0xc04453,0x77c8ad].map(color => new THREE.MeshPhysicalMaterial({
      color, metalness: .29, roughness: .33, clearcoat: .38,
      clearcoatRoughness: .29, envMapIntensity: 1.1, side: THREE.DoubleSide,
    }));
    const knotGeometry=new THREE.SphereGeometry(1,12,8);
    sets.forEach((o,n)=>{
      const group=new THREE.Group(),angle=THREE.MathUtils.degToRad(o.a),x=Math.sin(angle)*o.r,z=Math.cos(angle)*o.r,[w,hgt,d]=o.s;group.userData.gift={x,z,height:hgt,angle};this.scene.add(group);
      const paper=new THREE.MeshPhysicalMaterial({map:makeGiftTexture(n),metalness:.27,roughness:.37,clearcoat:.16,clearcoatRoughness:.36,envMapIntensity:1.0});
      const add=(geometry,material)=>{const mesh=new THREE.Mesh(geometry,material);mesh.castShadow=true;mesh.receiveShadow=true;group.add(mesh);return mesh;};
      const ribbon = ribbons[[0,1,2,1,0,2][n]];
      const wrap=add(makeGiftBoxGeometry(w,hgt,d),paper);wrap.name='gold-ascii-wrapping';
      const lid=add(makeGiftBoxGeometry(w+.022,.05,d+.022),paper);lid.position.y=hgt*.5-.023;
      // The bands run over the projecting lid as well as the body.
      add(new THREE.BoxGeometry(w+.035,hgt+.016,d*.135),ribbon);
      add(new THREE.BoxGeometry(w*.135,hgt+.020,d+.035),ribbon);
      const top=hgt*.5+.035,bowScale=w/.9;
      for(const side of [-1,1]){
        const points=[[0,.015,0],[side*.16,.15,-.02],[side*.34,.16,.035],[side*.37,.06,.09],[side*.23,.015,.1],[side*.035,.01,.015]].map(p=>new THREE.Vector3(p[0]*bowScale,top+p[1]*bowScale,p[2]));
        add(makeRibbonGeometry(points,.115*bowScale),ribbon).name='folded-bow-ribbon';
      }
      const knot=add(knotGeometry,ribbon);knot.position.set(0,top+.025,.015);knot.scale.set(.09,.055,.065);
      const front=[new THREE.Vector3(-.035,top,.02),new THREE.Vector3(-.09,top+.035,d*.28),new THREE.Vector3(-.15,top-.03,d*.53),new THREE.Vector3(-.18,top-.23,d*.55)];
      const side=[new THREE.Vector3(.035,top,-.015),new THREE.Vector3(w*.3,top+.025,-.1),new THREE.Vector3(w*.52,top-.035,-.13),new THREE.Vector3(w*.54,top-.21,-.16)];
      add(makeRibbonGeometry(front,.1,28),ribbon).name='draped-front-ribbon';add(makeRibbonGeometry(side,.095,28),ribbon).name='draped-side-ribbon';
      this.batchStaticMeshes([...group.children],group);
      group.renderOrder=-2;
      this.gifts.push(group);
    });
  }
  layoutGifts() {
    const scale=this.host.clientWidth<620?.72:.9;
    for(const gift of this.gifts||[]){const {x,z,height,angle}=gift.userData.gift;gift.scale.setScalar(scale);gift.position.set(x*scale,-.25+this.terrainHeightAt(x*scale,z*scale)+height*scale*.5+.018,z*scale);gift.rotation.y=angle;}
  }
  makeSnow() {
    const mobile=this.host.clientWidth<700,scale=mobile?.58:1,aspect=this.host.clientWidth/Math.max(1,this.host.clientHeight);
    this.snowExtent=Math.max(17,15.6*Math.tan(THREE.MathUtils.degToRad(19.5))*aspect+6);this.wind=new THREE.Vector2(1.45,.12);this.snowTime={value:0};
    this.snowDrift={value:new THREE.Vector2()};this.snowExtentUniform={value:this.snowExtent};this.snowGust={value:.6};
    this.snowLightPositions={value:Array.from({length:WINTER_LIGHTING.snowLightSlots},()=>new THREE.Vector4())};this.snowLightColors={value:Array.from({length:WINTER_LIGHTING.snowLightSlots},()=>new THREE.Color(0,0,0))};this.snowLightInvRange2={value:new Float32Array(WINTER_LIGHTING.snowLightSlots)};this.snowLightScratch=new THREE.Vector3();
    const width=73,height=49,data=new Float32Array(width*height),texture=new THREE.DataTexture(data,width,height,THREE.RedFormat,THREE.FloatType);
    texture.minFilter=texture.magFilter=THREE.NearestFilter;texture.generateMipmaps=false;this.weatherGround={width,height,data,texture,lastUpdate:-1};
    this.updateWeatherSurface(0,true);if(this.scene.fog?.isFogExp2)this.scene.fog.color.set(0x1b3248);
    this.windowSnowPositions={value:Array.from({length:4},()=>new THREE.Vector4())};
    this.windowSnowColors={value:Array.from({length:4},()=>new THREE.Color(0,0,0))};
    this.windowSnowNormals={value:Array.from({length:4},()=>new THREE.Vector3())};
    const orientation=new THREE.Quaternion();
    for(let i=0;i<Math.min(4,this.windowAreaLights?.length||0);i++){
      const light=this.windowAreaLights[i];light.getWorldPosition(this.snowLightScratch);light.getWorldQuaternion(orientation);
      this.windowSnowPositions.value[i].set(this.snowLightScratch.x,this.snowLightScratch.y,this.snowLightScratch.z,light.intensity*light.width*light.height*.06);
      this.windowSnowColors.value[i].copy(light.color);this.windowSnowNormals.value[i].set(0,0,-1).applyQuaternion(orientation);
    }
    const soft=makeNaturalSnowTexture(),crystal=makeNaturalSnowTexture(true);
    const layers=[{n:4000,size:.073,depth:[-14,-3],speed:1.2,map:soft,opacity:.79},{n:3600,size:.107,depth:[-3,4],speed:1.55,map:soft,opacity:.91},{n:1800,size:.14,depth:[4,10],speed:1.8,map:crystal,opacity:.78},{n:360,size:.21,depth:[10,13],speed:1.95,map:soft,opacity:.44},{n:1260,size:.146,depth:[-10,8],speed:0,map:soft,opacity:.48,powder:true}];
    for(const layer of layers){
      const count=Math.round(layer.n*scale),positions=new Float32Array(count*3),motion=new Float32Array(count*3),sizes=new Float32Array(count);
      for(let i=0;i<count;i++){const k=i*3;positions[k]=rand(-1,1);positions[k+1]=rand(-.55,17);positions[k+2]=rand(...layer.depth);motion[k]=rand(.85,1.5)*layer.speed;motion[k+1]=rand(0,Math.PI*2);motion[k+2]=rand(.65,1.35);sizes[i]=rand(.45,1.5);}
      // Seeds stay on the GPU. Only a clock and a shared wind offset change.
      const geometry=new THREE.BufferGeometry();geometry.setAttribute('position',new THREE.BufferAttribute(positions,3));geometry.setAttribute('snowMotion',new THREE.BufferAttribute(motion,3));geometry.setAttribute('snowSize',new THREE.BufferAttribute(sizes,1));
      const mat=new THREE.PointsMaterial({map:layer.map,color:0xe2eff8,size:layer.size,transparent:true,opacity:layer.opacity,sizeAttenuation:true,depthWrite:false});
      mat.onBeforeCompile=shader=>{
        shader.uniforms.winterTime=this.snowTime;shader.uniforms.winterDrift=this.snowDrift;shader.uniforms.winterExtent=this.snowExtentUniform;shader.uniforms.winterGust=this.snowGust;shader.uniforms.winterDepth={value:new THREE.Vector2(...layer.depth)};
        shader.uniforms.winterSnowLights=this.snowLightPositions;shader.uniforms.winterSnowLightColors=this.snowLightColors;shader.uniforms.winterSnowLightInvRange2=this.snowLightInvRange2;
        shader.uniforms.winterWindowLights=this.windowSnowPositions;shader.uniforms.winterWindowColors=this.windowSnowColors;shader.uniforms.winterWindowNormals=this.windowSnowNormals;
        let header=`attribute float snowSize; attribute vec3 snowMotion; uniform float winterTime; uniform vec2 winterDrift; uniform float winterExtent; uniform float winterGust; uniform vec2 winterDepth; varying vec2 vSnowSpin; varying float vWeatherFade;
`;
        let move=`transformed.x=mod(position.x*winterExtent+winterDrift.x+.20*sin(winterTime*.85+snowMotion.y)+winterExtent,2.0*winterExtent)-winterExtent;
transformed.z=winterDepth.x+mod(position.z-winterDepth.x+winterDrift.y+.10*sin(winterTime*.67+snowMotion.y),winterDepth.y-winterDepth.x);
transformed.y=17.0-mod(17.0-position.y+winterTime*snowMotion.x,17.55);
vWeatherFade=smoothstep(0.0,.35,min(transformed.z-winterDepth.x,winterDepth.y-transformed.z));
`;
        if(layer.powder){
          shader.uniforms.winterGroundMap={value:texture};
          header+=`uniform sampler2D winterGroundMap;
float winterPowderHeight(vec2 xz){
  vec2 grid=clamp(vec2((xz.x+winterExtent)/(2.0*winterExtent)*72.0,(xz.y+12.0)*2.0),vec2(0.0),vec2(72.0,48.0));
  vec2 base=min(floor(grid),vec2(71.0,47.0)),uv=(base+.5)/vec2(73.0,49.0),stepUV=1.0/vec2(73.0,49.0),f=grid-base;
  float a=texture2D(winterGroundMap,uv).r,b=texture2D(winterGroundMap,uv+vec2(stepUV.x,0.0)).r,c=texture2D(winterGroundMap,uv+vec2(0.0,stepUV.y)).r,d=texture2D(winterGroundMap,uv+stepUV).r;
  return mix(mix(a,b,f.x),mix(c,d,f.x),f.y);
}
`;
          move=`transformed.x=mod(position.x*winterExtent+winterDrift.x+.28*sin(winterTime*.7+snowMotion.y)+winterExtent,2.0*winterExtent)-winterExtent;
transformed.z=position.z+.30*sin(winterTime*.25+snowMotion.y);
float winterLift=.5+.5*sin(winterTime*.9+snowMotion.y);
transformed.y=winterPowderHeight(transformed.xz)+.027+(.072+.287*winterGust)*winterLift*winterLift;
vWeatherFade=(.25+.75*winterGust)*(.25+.75*sin(snowMotion.y+winterTime*.45)*sin(snowMotion.y+winterTime*.45));
`;
        }
        header+='uniform vec4 winterSnowLights[7]; uniform vec3 winterSnowLightColors[7]; uniform float winterSnowLightInvRange2[7]; uniform vec4 winterWindowLights[4]; uniform vec3 winterWindowColors[4]; uniform vec3 winterWindowNormals[4]; varying vec3 vSnowLight;\n';
        move+='vSnowLight=vec3(.49,.59,.72);vec3 winterSnowWorld=(modelMatrix*vec4(transformed,1.0)).xyz;for(int winterLight=0;winterLight<7;winterLight++){vec3 lightDelta=winterSnowLights[winterLight].xyz-winterSnowWorld;float distance2=dot(lightDelta,lightDelta),normalizedD2=distance2*winterSnowLightInvRange2[winterLight];float edge=max(0.0,1.0-normalizedD2*normalizedD2);float scatter=winterSnowLights[winterLight].w*edge*edge/(distance2+.09);vSnowLight+=winterSnowLightColors[winterLight]*scatter;}for(int wi=0;wi<4;wi++){vec3 delta=winterSnowWorld-winterWindowLights[wi].xyz;float d2=dot(delta,delta),facing=max(0.0,dot(winterWindowNormals[wi],delta*inversesqrt(max(.001,d2)))),edge=max(0.0,1.0-d2/36.0);vSnowLight+=winterWindowColors[wi]*winterWindowLights[wi].w*facing*edge*edge/(d2+.3);}\n';
        shader.vertexShader=header+shader.vertexShader.replace('#include <begin_vertex>','#include <begin_vertex>\n'+move).replace('gl_PointSize = size;','gl_PointSize = size * snowSize; vSnowSpin=vec2(cos(snowSize*17.3+winterTime*.35),sin(snowSize*17.3+winterTime*.35));');
        const sample=THREE.ShaderChunk.map_particle_fragment.replaceAll('gl_PointCoord','winterCoord(gl_PointCoord)');
        shader.fragmentShader='varying vec2 vSnowSpin; varying float vWeatherFade; varying vec3 vSnowLight; vec2 winterCoord(vec2 p){p-=.5;return vec2(vSnowSpin.x*p.x-vSnowSpin.y*p.y,vSnowSpin.y*p.x+vSnowSpin.x*p.y)+.5;}\n'+shader.fragmentShader.replace('#include <map_particle_fragment>',sample+'\ndiffuseColor.a*=vWeatherFade;diffuseColor.rgb*=vSnowLight;');
      };mat.customProgramCacheKey=()=>layer.powder?'nytree-area-lit-ground-powder-v4':'nytree-area-lit-gpu-blizzard-v4';
      const points=new THREE.Points(geometry,mat);points.frustumCulled=false;this.scene.add(points);this.snowSystems.push({g:geometry,pos:positions,vel:motion,n:count,points,powder:!!layer.powder,depth:layer.depth});
    }
  }
  updateWeatherSurface(t,force=false) {
    const field=this.weatherGround;
    if(!field||(!force&&t-field.lastUpdate<.1-1e-6))return;
    field.lastUpdate=t;
    const {width,height,data}=field,positions=this.terrainGeometry.attributes.position.array;
    // The weather grid starts at z=-12 and samples every second terrain row.
    const firstRow=(33-12)*4,step=2*233*3,extent=this.snowExtent;
    for(let column=0;column<width;column++){
      const x=-extent+column/(width-1)*extent*2;
      const offset=clamp((x+29)*4,0,232),left=Math.min(231,Math.floor(offset)),u=offset-left;
      let index=(firstRow*233+left)*3+1;
      for(let row=0;row<height;row++,index+=step){
        const y=positions[index];
        data[row*width+column]=-.25+(y+(positions[index+3]-y)*u);
      }
    }
    field.texture.needsUpdate=true;
  }
  configureRenderResolution(width,height) {
    const requested=typeof devicePixelRatio==='number'?devicePixelRatio:1;
    // Only the physical WebGL texture/viewport limits can constrain this size.
    const limit=this.renderer.capabilities?.maxTextureSize || Infinity;
    const ratio=Math.min(requested || 1,limit/width,limit/height);
    if(ratio!==this.renderPixelRatio){
      this.renderer.setPixelRatio(ratio);
      this.composer.setPixelRatio(ratio);
      this.renderPixelRatio=ratio;
    }
  }
  refreshSnowLightSources() {
    this.snowLightSources=[...(this.garlandSpills||[]).map(s=>s.light),...(this.lanternLights||[]),this.starLight,this.fireworkLight].filter(Boolean);
    this.snowLightSourceCount=this.snowLightSources.length;
  }
  updateSnowLightUniforms() {
    // Reuse fixed arrays and scratch vectors: no particle position uploads and
    // no allocations per frame. Fireworks never displace a permanent source.
    const count=(this.garlandSpills?.length||0)+(this.lanternLights?.length||0)+(this.starLight?1:0)+(this.fireworkLight?1:0);
    if(this.snowLightSourceCount!==count)this.refreshSnowLightSources();
    for(let i=0;i<WINTER_LIGHTING.snowLightSlots;i++){
      const light=this.snowLightSources[i];if(light&&light.visible&&light.intensity>0){light.getWorldPosition(this.snowLightScratch);this.snowLightPositions.value[i].set(this.snowLightScratch.x,this.snowLightScratch.y,this.snowLightScratch.z,light.intensity*.12);this.snowLightColors.value[i].copy(light.color);this.snowLightInvRange2.value[i]=1 / ((light.distance || 90) ** 2);}
      else{this.snowLightPositions.value[i].set(0,0,0,0);this.snowLightColors.value[i].setRGB(0,0,0);this.snowLightInvRange2.value[i]=0;}
    }
  }
  updateSnow(t,dt) {
    this.snowTime.value=t;
    const gust=smoothstep(.15,.9,.5+.5*Math.sin(t*.23+.7*Math.sin(t*.071))),windX=.96+.82*Math.sin(t*.105)+2.45*gust,windZ=.23*Math.sin(t*.16),blend=1-Math.exp(-dt*1.4);
    this.wind.x+=(windX-this.wind.x)*blend;this.wind.y+=(windZ-this.wind.y)*blend;
    this.snowDrift.value.x=(this.snowDrift.value.x+this.wind.x*dt)%(this.snowExtent*2);this.snowDrift.value.y+=this.wind.y*dt;this.snowGust.value=gust;
    this.chimneyWind.value.lerp(this.wind,1-Math.exp(-dt*.8));
    if(this.scene.fog?.isFogExp2)this.scene.fog.density=.019+.004*gust;if(this.heightFog)this.heightFog.value=.014+.006*gust;
    this.stars.material.uniforms.visibility.value=.85-.52*gust;
    this.updateSnowLightUniforms();
    this.updateWeatherSurface(t);
  }
  makeWorker() {
    this.routeTimeOffset=0;this.workerMotion={};
    this.worker = new THREE.Group();
    this.slip=new THREE.Group();
    this.scene.add(this.slip);
    this.slip.add(this.worker);
    this.shovelFrame = { left:new THREE.Vector3(), right:new THREE.Vector3(), top:new THREE.Vector3(), bottom:new THREE.Vector3(), x:new THREE.Vector3(), y:new THREE.Vector3(), z:new THREE.Vector3(), q:new THREE.Quaternion(), matrix:new THREE.Matrix4(), shoulder:new THREE.Vector3(), elbow:new THREE.Vector3(), target:new THREE.Vector3(), axis:new THREE.Vector3(), bend:new THREE.Vector3(), tmp:new THREE.Vector3(), upperTarget:new THREE.Vector3(), lowerTarget:new THREE.Vector3(), upperLocal:new THREE.Vector3(), lowerLocal:new THREE.Vector3(), desiredUpperLocal:new THREE.Vector3(), desiredLowerLocal:new THREE.Vector3(), localY:new THREE.Vector3(0,1,0) };
    this.workerTask = this.loadRiggedWorker().then(()=>true).catch(error=>{
      if (this.disposed) return false;
      console.warn('Using built-in worker',error);
      if (this.riggedWorkerRoot) this.riggedWorkerRoot.visible = false;
      if (this.riggedShovel) this.riggedShovel.visible = false;
      this.riggedMotion = null;
      this.makeFallbackWorker();
      this.finishLocalLightMaterials();
      this.staticPoseDirty = true;
      this.requestRender();
      return false;
    });
  }
  makeFallbackWorker() {
    const fallback = new THREE.Group();
    this.worker.add(fallback);
    this.workerFallback = fallback;
    const coat = new THREE.MeshStandardMaterial({ color: 0xdd4921, roughness: .72 });
    const coatLight = new THREE.MeshStandardMaterial({ color: 0xf6a63a, roughness: .68 });
    const seam = new THREE.MeshStandardMaterial({ color: 0x2a1820, roughness: .86 });
    const skin = new THREE.MeshStandardMaterial({ color: 0xe7b995, roughness: .72 });
    const glove = new THREE.MeshStandardMaterial({ color: 0x202c34, roughness: .75 });
    const dark = new THREE.MeshStandardMaterial({ color: 0x1b2932, roughness: .8 });
    const snow = new THREE.MeshStandardMaterial({ color: 0xe6f4f7, roughness: .84 });
    const scarfMat = new THREE.MeshStandardMaterial({ color: 0xd35443, roughness: .74 });
    const metal = new THREE.MeshStandardMaterial({ color: 0x9eb5bd, metalness: .67, roughness: .28 });
    const add = (geo, mat, x, y, z, parent = fallback) => { const m = new THREE.Mesh(geo, mat); m.position.set(x, y, z); m.castShadow = true; m.receiveShadow = true; parent.add(m); return m; };

    // A padded coat with a visible hem, collar, stitching, pockets and toggles.
    const body = add(new THREE.CapsuleGeometry(.25, .43, 6, 14), coat, 0, .68, 0);
    body.scale.set(1.03, 1.08, .82);
    add(new THREE.BoxGeometry(.38, .08, .1), coatLight, 0, .91, .125);
    const hem = add(new THREE.TorusGeometry(.205, .026, 8, 24), seam, 0, .44, 0); hem.rotation.x = Math.PI / 2; hem.scale.set(1, .74, 1);
    const zipper = add(new THREE.BoxGeometry(.018, .47, .018), new THREE.MeshStandardMaterial({ color: 0xb6c7c8, metalness: .55, roughness: .38 }), 0, .68, .211);
    for (let i = 0; i < 4; i++) add(new THREE.SphereGeometry(.021, 10, 8), new THREE.MeshStandardMaterial({ color: 0xe2bd67, metalness: .45, roughness: .4 }), 0, .53 + i * .1, .226);
    [-1, 1].forEach(side => {
      const pocket = add(new THREE.BoxGeometry(.13, .12, .035), coatLight, side * .145, .58, .17); pocket.rotation.z = side * -.08;
      const pocketFlap = add(new THREE.BoxGeometry(.14, .038, .045), seam, side * .145, .645, .188); pocketFlap.rotation.z = side * -.08;
      add(new THREE.SphereGeometry(.025, 12, 8), scarfMat, side * .255, .82, .005);
    });

    // Hood and winter face are built in layers, so the features stay legible at scene scale.
    const hood = add(new THREE.SphereGeometry(.235, 20, 16), coat, 0, 1.19, -.055); hood.scale.set(1.04, 1.15, .88);
    const head = add(new THREE.SphereGeometry(.177, 24, 18), skin, 0, 1.22, .065); head.scale.set(.94, 1.08, .78);
    [-1, 1].forEach(side => {
      const ear = add(new THREE.SphereGeometry(.047, 14, 10), skin, side * .17, 1.2, .055); ear.scale.set(.8, 1.05, .72);
      const cheek = add(new THREE.SphereGeometry(.046, 14, 10), new THREE.MeshStandardMaterial({ color: 0xeaa18e, roughness: .8 }), side * .083, 1.17, .181); cheek.scale.set(1.15, .55, .4);
      add(new THREE.SphereGeometry(.018, 10, 8), new THREE.MeshBasicMaterial({ color: 0x18252c }), side * .061, 1.245, .205);
      const brow = add(new THREE.BoxGeometry(.052, .012, .014), dark, side * .061, 1.279, .203); brow.rotation.z = side * -.12;
    });
    const nose = add(new THREE.SphereGeometry(.034, 14, 10), skin, 0, 1.205, .214); nose.scale.set(.7, .72, .72);
    const smilePath = new THREE.CatmullRomCurve3([new THREE.Vector3(-.032, 1.157, .202), new THREE.Vector3(0, 1.148, .208), new THREE.Vector3(.032, 1.157, .202)]);
    fallback.add(new THREE.Mesh(new THREE.TubeGeometry(smilePath, 8, .008, 5, false), new THREE.MeshBasicMaterial({ color: 0x7a493b })));
    // Knit cap with ribbed hem, crown and pom-pom.
    const cap = add(new THREE.SphereGeometry(.19, 20, 14, 0, Math.PI * 2, 0, Math.PI * .55), scarfMat, 0, 1.39, .035); cap.scale.set(1.02, .88, .9);
    const hatBand = add(new THREE.TorusGeometry(.171, .035, 8, 20), snow, 0, 1.355, .036); hatBand.rotation.x = Math.PI / 2; hatBand.scale.set(1, .9, 1);
    add(new THREE.SphereGeometry(.048, 12, 10), snow, 0, 1.535, .035);

    // Scarf wraps the neck and trails down the back of the coat.
    const scarfRing = add(new THREE.TorusGeometry(.18, .058, 10, 24), scarfMat, 0, .995, .015); scarfRing.rotation.x = Math.PI / 2; scarfRing.scale.set(1, .85, 1);
    const scarfTail = add(new THREE.BoxGeometry(.09, .31, .055), scarfMat, -.105, .83, .185); scarfTail.rotation.z = -.18;
    const scarfEnd = add(new THREE.BoxGeometry(.095, .06, .058), snow, -.132, .67, .19); scarfEnd.rotation.z = -.18;

    // Articulated shoulder and hip pivots make the shoveling gait more coherent.
    this.arms = []; this.legs = []; this.armForearms = []; this.legShins = []; this.workerHands = [];
    [-1, 1].forEach(side => {
      const arm = new THREE.Group(); arm.position.set(side * .22, .85, .015); fallback.add(arm); this.arms.push(arm);
      const upper = add(new THREE.CapsuleGeometry(.071, .22, 4, 10), coat, 0, -.15, .005, arm); upper.rotation.z = side * .12;
      add(new THREE.SphereGeometry(.078, 12, 10), coatLight, 0, -.31, .015, arm);
      const fore = new THREE.Group(); fore.position.set(0, -.32, .015); arm.add(fore); this.armForearms.push(fore);
      const sleeve = add(new THREE.CapsuleGeometry(.062, .18, 4, 10), coatLight, 0, -.12, 0, fore);
      const cuff = add(new THREE.CylinderGeometry(.064, .069, .075, 12), scarfMat, 0, -.25, 0, fore);
      const hand = add(new THREE.SphereGeometry(.078, 14, 10), glove, 0, -.34, .018, fore); hand.scale.set(1.05, .85, .9); this.workerHands.push(hand);

      const leg = new THREE.Group(); leg.position.set(side * .115, .42, .005); fallback.add(leg); this.legs.push(leg);
      const trousers = add(new THREE.CapsuleGeometry(.08, .2, 4, 10), dark, 0, -.13, 0, leg);
      const knee = add(new THREE.SphereGeometry(.075, 12, 10), seam, 0, -.28, .01, leg);
      const shin = new THREE.Group(); shin.position.set(0, -.3, 0); leg.add(shin); this.legShins.push(shin);
      add(new THREE.CapsuleGeometry(.073, .13, 4, 10), dark, 0, -.1, 0, shin);
      const boot = add(new THREE.BoxGeometry(.17, .13, .27), glove, 0, -.26, .06, shin);
      add(new THREE.BoxGeometry(.177, .035, .28), new THREE.MeshStandardMaterial({ color: 0x8297a0, roughness: .82 }), 0, -.323, .065, shin);
      add(new THREE.BoxGeometry(.07, .014, .03), metal, 0, -.19, .198, shin);
    });
    // A shaped steel scoop, ferrule, wooden shaft and gripped crossbar.
    const shovel = new THREE.Group(); this.slip.add(shovel);
    const shaft = add(new THREE.CylinderGeometry(.024, .03, .92, 12), new THREE.MeshStandardMaterial({ color: 0x99744c, roughness: .65 }), 0, -.43, 0, shovel);
    const ferrule = add(new THREE.CylinderGeometry(.033, .038, .12, 12), metal, 0, -.86, 0, shovel);
    add(new THREE.SphereGeometry(.029,12,8), glove, 0, .027, 0, shovel);
    const blade = new THREE.Mesh(makeShovelBlade(), new THREE.MeshStandardMaterial({
      vertexColors:true,metalness:.46,roughness:.35,side:THREE.DoubleSide
    }));
    blade.position.set(0,-.84,.045);
    blade.castShadow=true;
    shovel.add(blade);
    const lowerGrip = add(new THREE.CylinderGeometry(.038,.038,.16,12), glove, 0, -.3, 0, shovel);
    this.workerParts = {body, arms:this.arms, legs:this.legs, armForearms:this.armForearms,
      legShins:this.legShins, hands:this.workerHands, shovel, shaft, blade, lowerGrip};
    this.fallbackGripPoints = {left:this.workerHands[0], right:this.workerHands[1]};
  }
  makeWinterBreath(root) {
    const mouth = root.getObjectByName('reference-head-reference-smile-cavity');
    if (!mouth) return;
    mouth.geometry.computeBoundingBox();
    const bounds = mouth.geometry.boundingBox;
    const anchor = bounds.getCenter(new THREE.Vector3());
    anchor.z = bounds.max.z;
    const geometry = new THREE.BufferGeometry();
    const count = 10;
    const position = new THREE.BufferAttribute(new Float32Array(count * 3), 3);
    const age = new THREE.BufferAttribute(new Float32Array(count).fill(1), 1);
    geometry.setAttribute('position', position.setUsage(THREE.DynamicDrawUsage));
    geometry.setAttribute('breathAge', age.setUsage(THREE.DynamicDrawUsage));
    const material = new THREE.PointsMaterial({
      map:makeChimneyMask(), color:0xe4f5ff, size:.62, opacity:.165,
      transparent:true, depthWrite:false,
    });
    material.onBeforeCompile = shader => {
      shader.vertexShader = 'attribute float breathAge; varying float breathFade;\n' +
        shader.vertexShader.replace('gl_PointSize = size;', `
          gl_PointSize = size * (.16 + .84 * breathAge);
          breathFade = smoothstep(0.0,.14,breathAge) * (1.0-smoothstep(.16,1.0,breathAge));`);
      shader.fragmentShader = 'varying float breathFade;\n' + shader.fragmentShader
        .replace('#include <map_particle_fragment>', '#include <map_particle_fragment>\ndiffuseColor.a *= breathFade;');
    };
    const cloud = new THREE.Points(geometry, material);
    cloud.frustumCulled = false;
    cloud.name = 'worker-breath';
    this.scene.add(cloud);
    this.breath = {mouth, anchor, cloud, age, position, cursor:0, next:0,
      puffs:Array.from({length:count},()=>({origin:new THREE.Vector3(),velocity:new THREE.Vector3(),born:-10}))};
  }

  updateWinterBreath(t, motion) {
    const b = this.breath;
    if (!b) return;
    const phase = motion.clearing ? motion.stroke : (t % 2.8) / 2.8;
    if (phase > .57 && phase < .74 && t >= b.next) {
      const puff = b.puffs[b.cursor++ % b.puffs.length];
      b.next = t + .062;
      puff.born = t;
      b.mouth.localToWorld(puff.origin.copy(b.anchor));
      puff.velocity.set(.055*Math.sin(t*35),.06,.53).applyQuaternion(
        this.riggedBones.get('head').getWorldQuaternion(this.motionFrame.worldQ));
      puff.origin.addScaledVector(puff.velocity,.05);
    }
    let count = 0;
    for (const puff of b.puffs) {
      const age = (t-puff.born)/.89;
      if (age < 0 || age >= 1) continue;
      const p = puff.origin, v = puff.velocity, drift = age*age;
      const advance = age*(.95-.44*age);
      b.position.setXYZ(count,p.x+v.x*advance+this.wind.x*.089*drift,
        p.y+v.y*advance+.23*drift,p.z+v.z*advance+this.wind.y*.095*drift);
      b.age.setX(count++,age);
    }
    b.cloud.visible = count > 0;
    if (!count) return;
    b.cloud.geometry.setDrawRange(0,count);
    b.age.needsUpdate = b.position.needsUpdate = true;
  }


  async loadRiggedWorker() {
    const loader=new GLTFLoader(),base=new URL('../models/winter-worker/',import.meta.url),body=await loader.loadAsync(new URL('WinterKeeper.glb?v=4abfe35f7230',base).href);
    if(this.disposed)return;
    const root=body.scene,bones=new Map(),eyes=[];this.finishWorkerMaterials(root);
    const normalize=name=>name.replace(/[ .:/\[\]]/g,'').toLowerCase();
    root.traverse(object=>{if(object.isBone)bones.set(normalize(object.name),object);if(object.isMesh){object.castShadow=true;object.receiveShadow=true;object.frustumCulled=false;if(!object.material.transparent)object.renderOrder=-3;}if(object.name.startsWith('reference-blinking-eye'))eyes.push(object);});
    root.updateMatrixWorld(true);const bounds=new THREE.Box3().setFromObject(root,true),size=bounds.getSize(new THREE.Vector3()),scale=1.78/Math.max(size.y,.01);root.scale.setScalar(scale);root.position.y=-bounds.min.y*scale;
    this.worker.add(root);this.riggedWorkerRoot=root;this.workerAppearance={eyes};
    this.scarfEnds=['scarf-long','scarf-short'].map(name=>root.getObjectByName(name)).filter(Boolean)
      .map(node=>({node,rest:node.quaternion.clone()}));
    const tool = new THREE.Group(); this.slip.add(tool); this.riggedShovel = tool;
    this.riggedBones = bones;
    // These are the mitten centers. Hand-slot bones are accessory pivots and
    // can shift away from the animated hands during the tools clip.
    this.riggedGripPoints = { left:bones.get('handl'), right:bones.get('handr') };
    this.shovelFrame.inverseQ = new THREE.Quaternion();
    const wood = new THREE.MeshStandardMaterial({ color:0x9a7149, roughness:.68 });
    const steel = new THREE.MeshStandardMaterial({ color:0x9db8c2, metalness:.63, roughness:.32, side:THREE.DoubleSide });
    // A continuous shaft through both palms. Round the exposed butt above the top hand.
    const profile=[[0,-.82],[.029,-.82],[.026,-.62],[.022,-.18],[.023,.074],
      [.026,.093],[.025,.105],[.019,.114],[.011,.119],[0,.121]];
    const handle=new THREE.Mesh(new THREE.LatheGeometry(profile.map(([r,y])=>new THREE.Vector2(r,y)),16),wood);
    handle.castShadow=true;
    tool.add(handle);
    this.riggedLowerGrip=new THREE.Object3D();
    tool.add(this.riggedLowerGrip);
    const pivot=this.scoopPivot=new THREE.Group();
    pivot.position.set(0,-1.3,0);tool.add(pivot);
    const bladeMetal = new THREE.MeshStandardMaterial({vertexColors:true, metalness:.46, roughness:.35, side:THREE.DoubleSide});
    const scoop = new THREE.Mesh(makeShovelBlade(), bladeMetal);
    scoop.position.set(0,.36,0);
    scoop.castShadow = true;
    pivot.add(scoop);
    this.riggedShovelBlade = scoop;
    const socket=this.bladeSocket=new THREE.Mesh(new THREE.CylinderGeometry(.034,.051,1,14),steel);
    this.socketTop=new THREE.Vector3(0,-.794,0);
    this.socketDelta=new THREE.Vector3();
    socket.castShadow=true;
    tool.add(socket);
    // An asymmetric bank of packed snow, flat underneath and scalloped
    // on the leading side. Reuse the mesh throughout each stroke.
    const load=new THREE.SphereGeometry(1,28,14),points=load.attributes.position;
    for(let i=0;i<points.count;i++){
      const x=points.getX(i),y=points.getY(i),z=points.getZ(i);
      const u=(y+1)*.5;
      const grain=.071*Math.sin(12*x+5*y)+.05*Math.cos(17*x-6*z)+.033*Math.sin(27*x+8*z);
      const height=Math.max(0,u+grain*(1-y*y));
      points.setXYZ(i,x*(1-.18*y),height,Math.max(-.15,z*(1.08+grain)-.14*u));
    }
    load.computeVertexNormals();

    const snowLoad = new THREE.Mesh(load, new THREE.MeshStandardMaterial({color:WINTER_LIGHTING.snow,roughness:.97}));
    snowLoad.position.set(0,-.225,.037);
    snowLoad.visible = false;
    scoop.add(snowLoad);
    this.shovelSnowLoad = snowLoad;
    this.initRiggedAnimation(root,body);
    this.makeWinterBreath(root);
    this.finishLocalLightMaterials();this.riggedWorkerReady = true;this.staticPoseDirty=true;this.requestRender?.();
  }
  syncShovelToHands(grips,tool,lowerGrip,minScale=.62) {
    const frame=this.shovelFrame;
    if(!grips?.left||!grips?.right||!tool||!frame)return;
    grips.left.getWorldPosition(frame.left);grips.right.getWorldPosition(frame.right);
    const leftIsUpper=frame.left.y>=frame.right.y;frame.top.copy(leftIsUpper?frame.left:frame.right);frame.bottom.copy(leftIsUpper?frame.right:frame.left);
    frame.y.subVectors(frame.top,frame.bottom);const span=frame.y.length();
    if(span<.12){this.worker.getWorldQuaternion(frame.q);frame.y.set(0,1,-.24).applyQuaternion(frame.q);}
    frame.y.normalize();if(frame.y.y<0)frame.y.negate();this.worker.getWorldQuaternion(frame.q);
    frame.x.set(1,0,0).applyQuaternion(frame.q);frame.x.addScaledVector(frame.y,-frame.x.dot(frame.y)).normalize();frame.z.crossVectors(frame.x,frame.y).normalize();frame.y.crossVectors(frame.z,frame.x).normalize();frame.matrix.makeBasis(frame.x,frame.y,frame.z);
    tool.position.copy(frame.top);tool.quaternion.setFromRotationMatrix(frame.matrix);
    const floor=this.groundAt(frame.top.x,frame.top.z);
    tool.scale.y=clamp((frame.top.y-floor)/(1.33*Math.max(frame.y.y,.55)),minScale,1.08);
    if(lowerGrip)lowerGrip.position.y=-clamp(span/tool.scale.y,.16,.62);tool.updateMatrixWorld(true);
  }
  syncFallbackShovel() {
    this.syncShovelToHands(this.fallbackGripPoints,this.workerParts?.shovel,this.workerParts?.lowerGrip,.2);
  }
  initRiggedAnimation(root,body) {
    const walking=body.animations.find(clip=>clip.name==='Walking_A');if(!walking)throw new Error('Walking animation missing.');
    const bindPoses=new Map();
    this.riggedBones.forEach(bone=>{
      bindPoses.set(bone.name,{bone,position:bone.position.clone(),quaternion:bone.quaternion.clone(),scale:bone.scale.clone()});
    });
    const bindings=[];
    for(const track of walking.tracks){const dot=track.name.lastIndexOf('.'),pose=bindPoses.get(track.name.slice(0,dot)),property=track.name.slice(dot+1);if(pose&&['position','quaternion','scale'].includes(property))bindings.push({pose,property,sample:track.createInterpolant()});}
    this.riggedMotion={bindPoses,bindings,duration:walking.duration,weight:0,phase:0,gazeYaw:0,gazePitch:0,eyeX:0,eyeY:0,gazeFuture:{}};
    this.rigBaseY=root.position.y;this.rigBasePosition=root.position.clone();
    if(this.workerAppearance){this.workerAppearance.gazeParts=[];for(const eye of this.workerAppearance.eyes)for(const part of eye.children)if(part.name.startsWith('reference-gaze-')||part.material?.name==='reference-black-trim'||part.position.z>.040)this.workerAppearance.gazeParts.push({part,base:part.position.clone()});}
    this.motionFrame={a:new THREE.Vector3(),b:new THREE.Vector3(),end:new THREE.Vector3(),axis:new THREE.Vector3(),bend:new THREE.Vector3(),armBend:new THREE.Vector3(),kneeBend:new THREE.Vector3(),elbow:new THREE.Vector3(),from:new THREE.Vector3(),to:new THREE.Vector3(),target:new THREE.Vector3(),top:new THREE.Vector3(),bottom:new THREE.Vector3(),x:new THREE.Vector3(),y:new THREE.Vector3(),z:new THREE.Vector3(),up:new THREE.Vector3(0,1,0),q:new THREE.Quaternion(),parentQ:new THREE.Quaternion(),delta:new THREE.Quaternion(),worldQ:new THREE.Quaternion(),matrix:new THREE.Matrix4(),local:new THREE.Vector3(),groundQ:new THREE.Quaternion(),groundNormal:new THREE.Vector3()};
    Object.assign(this.motionFrame,{gazeOrigin:new THREE.Vector3(),gazeTarget:new THREE.Vector3(),gazeWork:new THREE.Vector3(),gazeAhead:new THREE.Vector3(),gazeDirection:new THREE.Vector3(),gazeRight:new THREE.Vector3(1,0,0),gazeQ:new THREE.Quaternion(),gazeYawQ:new THREE.Quaternion(),gazePitchQ:new THREE.Quaternion()});
    this.feet=[];this.worker.updateWorldMatrix(true,true);this.worker.getWorldQuaternion(this.motionFrame.q).invert();
    for (const side of ['l','r']) {
      const bone = this.riggedBones.get('foot'+side);
      const upper = this.riggedBones.get('upperleg'+side), lower = this.riggedBones.get('lowerleg'+side);
      const position = bone.getWorldPosition(new THREE.Vector3());
      const local = this.worker.worldToLocal(position.clone());
      const hip = upper.getWorldPosition(new THREE.Vector3()), knee = lower.getWorldPosition(new THREE.Vector3());
      this.feet.push({
        side, bone, upper, lower, soleHeight:local.y, stanceX:local.x, stanceZ:local.z,
        maxReach:hip.distanceTo(knee)+knee.distanceTo(position),
        target:position.clone(), lastPosition:position,
        flatQ:bone.getWorldQuaternion(new THREE.Quaternion()).premultiply(this.motionFrame.q),
        canPlant:true, lastPrint:-10,
      });
    }
    for(const foot of this.feet){const sole=foot.bone.children.find(o=>o.name.startsWith('rounded-rubber-sole'));const box=sole?new THREE.Box3().setFromObject(sole):null,center=box?box.getCenter(new THREE.Vector3()):foot.lastPosition.clone();center.y=foot.lastPosition.y;foot.soleOffset=foot.bone.worldToLocal(center);const localBox=new THREE.Box3(),inverse=this.worker.matrixWorld.clone().invert(),point=new THREE.Vector3();if(sole)for(let i=0;i<sole.geometry.attributes.position.count;i++){point.fromBufferAttribute(sole.geometry.attributes.position,i).applyMatrix4(sole.matrixWorld).applyMatrix4(inverse);localBox.expandByPoint(point);}const size=localBox.getSize(new THREE.Vector3());foot.soleWidth=size.x*.93;foot.soleLength=size.z*.93;}
    this.footprintData=[];this.footprintCursor=0;
    this.armReach=['l','r'].map((side,i)=>({upper:this.riggedBones.get('upperarm'+side),lower:this.riggedBones.get('lowerarm'+side),hand:this.riggedBones.get('hand'+side),unit:new THREE.Vector3(),shoulder:new THREE.Vector3(),length:1.3*workerShovelScale-(i?.22:0),bound:0}));this.motionFrame.capVector=new THREE.Vector3();this.motionFrame.bladeAnchor=new THREE.Vector3();
  }
  // Rotate the current bone direction toward the solved hinge. Keeping the
  // original twist avoids the sleeve flips caused by assuming every bone is Y.
  solveRiggedLimb(upper,lower,end,target,bendDirection) {
    const f=this.motionFrame;if(!upper||!lower||!end)return;
    upper.getWorldPosition(f.a);lower.getWorldPosition(f.b);end.getWorldPosition(f.end);
    const l1=f.a.distanceTo(f.b),l2=f.b.distanceTo(f.end),raw=f.axis.subVectors(target,f.a).length(),distance=clamp(raw,Math.abs(l1-l2)+.004,l1+l2-.004);f.axis.normalize();
    f.bend.copy(bendDirection).addScaledVector(f.axis,-bendDirection.dot(f.axis));if(f.bend.lengthSq()<.001)f.bend.set(1,0,0).addScaledVector(f.axis,-f.axis.x);f.bend.normalize();
    const along=(l1*l1-l2*l2+distance*distance)/(2*distance),height=Math.sqrt(Math.max(0,l1*l1-along*along));f.elbow.copy(f.a).addScaledVector(f.axis,along).addScaledVector(f.bend,height);
    f.from.subVectors(f.b,f.a).normalize();f.to.subVectors(f.elbow,f.a).normalize();upper.getWorldQuaternion(f.worldQ);f.delta.setFromUnitVectors(f.from,f.to);f.worldQ.premultiply(f.delta);upper.parent.getWorldQuaternion(f.parentQ).invert();upper.quaternion.copy(f.parentQ.multiply(f.worldQ));upper.updateWorldMatrix(false,false);
    lower.getWorldPosition(f.b);end.getWorldPosition(f.end);f.from.subVectors(f.end,f.b).normalize();f.to.subVectors(target,f.b).normalize();lower.getWorldQuaternion(f.worldQ);f.delta.setFromUnitVectors(f.from,f.to);f.worldQ.premultiply(f.delta);lower.parent.getWorldQuaternion(f.parentQ).invert();lower.quaternion.copy(f.parentQ.multiply(f.worldQ));lower.updateWorldMatrix(false,false);
  }
  updateRiggedBody(motion,dt) {
    const state=this.riggedMotion;if(!state)return;
    state.phase=motion.gait;
    const desired=motion.cadence*(motion.clearing?.24:.15);
    state.weight+=(desired-state.weight)*(1-Math.exp(-dt*12));
    const poseTime=(state.phase%1)*state.duration;state.poseTime=poseTime;
    // Sampling explicitly also resets channels whose authored value is static.
    // AnimationMixer caches such values and cannot see later procedural edits.
    state.bindPoses.forEach(pose=>{pose.bone.position.copy(pose.position);pose.bone.quaternion.copy(pose.quaternion);pose.bone.scale.copy(pose.scale);});
    for(const binding of state.bindings){const value=binding.sample.evaluate(poseTime),target=binding.pose.bone[binding.property];target.fromArray(value);if(binding.property==='quaternion')target.slerp(binding.pose.quaternion,1-state.weight);else target.lerp(binding.pose[binding.property],1-state.weight);}
    const drive=motion.drive,windup=motion.windup,brace=windup+.62*motion.lift*motion.load;
    const fill=this.snowScoop.fill;
    const effort=clamp(fill*.90+.1,0,1);
    const braceDown=gesture(motion.chase,1.55,2.34,2.63,3.45);
    const lean=.112+.043*motion.drag+.319*drive+(.102+.066*effort)*windup-.121*motion.toss+.18*braceDown;
    state.lean=(state.lean||0)+(lean-(state.lean||0))*(1-Math.exp(-dt*11));
    const bones=this.riggedBones,hips=bones.get('hips'),spine=bones.get('spine'),chest=bones.get('chest');
    const strideRoll=Math.sin(motion.gait*Math.PI*2)*motion.cadence;
    const pivotWeight=motion.direction*motion.turn*Math.sin(6*Math.PI*motion.turnProgress);
    const transfer=strideRoll+.93*pivotWeight;
    // The pelvis leads the throw. The shoulders trail it into follow-through.
    const turn=.722*motion.toss-.142*windup-.069*drive
      +.15*motion.drag+.117*motion.swing-.21*motion.direction*motion.turn;
    const lead=motion.clearing?smoothstep(.545,.70,motion.stroke)*(1-smoothstep(.756,.95,motion.stroke)):0;
    hips.rotation.z+=.033*transfer;
    hips.rotation.y+=.124*lead-.038*strideRoll-.107*motion.swing;
    spine.rotation.x+=.46*state.lean;
    spine.rotation.y+=.39*turn+.032*strideRoll;
    chest.rotation.x+=.54*state.lean;
    chest.rotation.y+=.61*turn+.037*strideRoll;
    chest.rotation.z+=-.029*transfer-.058*motion.toss+.033*windup-.042*motion.drag;
    if(motion.drag){
      const neck=bones.get('neck');
      neck.rotation.y-=.088*motion.drag+.066*motion.swing;
      neck.rotation.x+=.029*strideRoll-.02*motion.swing;
      neck.rotation.z+=.039*motion.drag+.024*strideRoll;
    }
    for(const side of ['l','r']){
      const clavicle=bones.get('clavicle'+side);
      if(!clavicle)continue;
      const sign=side==='l'?1:-1;
      clavicle.rotation.y-=sign*(.09+.135*drive+.04*brace+.046*motion.lift-.132*motion.drag);
      clavicle.rotation.z+=sign*((side==='l'?.055:-.025)+.096*motion.lift+.018*drive-.15*motion.drag);
    }
    const bob=motion.cadence*(.5-.5*Math.cos(4*Math.PI*motion.gait));
    this.riggedWorkerRoot.position.set(
      this.rigBasePosition.x+.032*transfer+.014*motion.drag*strideRoll-.014*motion.drag+.095*lead-.026*windup,
      this.rigBaseY-.135*braceDown-.065*drive-(.035+.018*effort)*windup-.018*motion.cadence+.018*bob+motion.drag*(.013*bob-.012)+.003*Math.sin(this.elapsed*2.1),
      this.rigBasePosition.z+.012*motion.swing+.032*drive-.065*windup+.047*motion.toss);

    if(this.workerAppearance){const phase=this.elapsed%4.7,blink=1-.96*Math.exp(-(((phase-4.3)/.065)**2));for(const eye of this.workerAppearance.eyes)eye.scale.y=blink;}
    // A glance and a single wink on the return walk.
    const u=-motion.x/Math.max(.1,this.workerRouteRange);
    const greet=motion.stage==='return'?smoothstep(-.42,-.13,u)*(1-smoothstep(.11,.35,u)):0;
    state.greeting=greet;
    if(greet&&this.workerAppearance.eyes.length===2){
      this.workerAppearance.eyes[0].scale.y*=1-.91*Math.exp(-((motion.x/.097)**2));
      this.workerAppearance.eyes[1].scale.y*=1-.16*greet;
    }
    for(let i=0;i<this.scarfEnds.length;i++){
      const {node,rest}=this.scarfEnds[i],phase=this.elapsed*4.8+.71*i;
      const gust=clamp((this.wind.x-motion.speed*motion.direction)*.212,-.3,1);
      node.quaternion.copy(rest);
      const sway=.5*motion.toss-.26*windup+.23*motion.turn;
      const fall=gesture(motion.chase,.19,.63,1.21,2.13);
      node.rotateX(-.048+.27*Math.abs(gust)+(.048+.084*Math.abs(gust))*Math.sin(phase)+.16*sway+.18*fall);
      node.rotateY(-Math.sin(motion.yaw)*.16*gust+.09*Math.cos(phase*.64));
      node.rotateZ(.115*Math.sin(phase*.48)+.25*sway);
      node.rotateY((i?-1.27:1.24)*fall);
    }
    this.fitRiggedStance(motion,dt);
  }
  updateWorkerGaze(m,dt) {
    const state=this.riggedMotion,head=this.riggedBones.get('head'),f=this.motionFrame;if(!state||!head)return;
    const future=sampleWorkerMotion(this.elapsed+this.routeTimeOffset+.55,this.workerRouteRange||7.5,state.gazeFuture);
    f.gazeAhead.set(Math.sin(future.yaw)*2,1.35,Math.cos(future.yaw)*2).add(this.worker.position);f.gazeTarget.copy(f.gazeAhead);
    if (m.clearing) {
      // Look along the cleared edge between strokes, then follow the scoop.
      f.gazeTarget.z += .9;
      this.riggedShovelBlade.getWorldPosition(f.gazeWork);f.gazeWork.y+=.08;
      const focus=smoothstep(.01,.19,m.stroke)*(1-smoothstep(.55,.73,m.stroke));f.gazeTarget.lerp(f.gazeWork,focus);
      this.worker.localToWorld(f.gazeAhead.set(1.42,.42,.76));f.gazeTarget.lerp(f.gazeAhead,m.toss*.85);
    }
    if(m.chase>-.63&&m.chase<3.6){
      this.animals[1].mesh.getWorldPosition(f.gazeWork);
      f.gazeWork.y+=.36;
      f.gazeTarget.lerp(f.gazeWork,gesture(m.chase,-.63,-.16,1.3,3.6));
    }
    if(state.greeting)f.gazeTarget.lerp(this.camera.position,state.greeting);
    if(this.workerAppearance?.eyes.length===2){this.workerAppearance.eyes[0].getWorldPosition(f.gazeOrigin);this.workerAppearance.eyes[1].getWorldPosition(f.gazeWork);f.gazeOrigin.add(f.gazeWork).multiplyScalar(.5);}else head.getWorldPosition(f.gazeOrigin);
    // Solve relative to this frame's authored head pose, so offsets cannot build
    // up over repeated cycles. The eyes finish the glance beyond the neck cone.
    head.getWorldQuaternion(f.gazeQ).invert();f.gazeDirection.subVectors(f.gazeTarget,f.gazeOrigin).applyQuaternion(f.gazeQ).normalize();
    const rawYaw=Math.atan2(f.gazeDirection.x,f.gazeDirection.z),rawPitch=Math.atan2(-f.gazeDirection.y,Math.hypot(f.gazeDirection.x,f.gazeDirection.z));
    const limit=.34+.63*state.greeting;
    let yaw=clamp(rawYaw,-limit,limit),pitch=clamp(rawPitch,-.12-.14*state.greeting,.27);
    const angle=Math.hypot(yaw,pitch);if(angle>limit){yaw*=limit/angle;pitch*=limit/angle;}
    state.gazeYaw+=(yaw-state.gazeYaw)*(1-Math.exp(-dt*6.5));state.gazePitch+=(pitch-state.gazePitch)*(1-Math.exp(-dt*5.5));
    f.gazeYawQ.setFromAxisAngle(f.up,state.gazeYaw);f.gazePitchQ.setFromAxisAngle(f.gazeRight,state.gazePitch);const neck=this.riggedBones.get('neck');
    if(neck){
      // Apply the glance along the cervical chain in the authored head basis.
      const glance=f.delta.copy(f.gazeYawQ).multiply(f.gazePitchQ);
      f.worldQ.identity().slerp(glance,.38);
      f.parentQ.copy(head.quaternion).multiply(f.worldQ).multiply(f.groundQ.copy(head.quaternion).invert());
      neck.quaternion.multiply(f.parentQ);
      head.quaternion.multiply(f.worldQ.invert().multiply(glance));
      neck.updateWorldMatrix(false,false);
    }else head.quaternion.multiply(f.gazeYawQ).multiply(f.gazePitchQ);
    const eyeX=clamp((rawYaw-state.gazeYaw)*.018,-.012,.012),eyeY=clamp(-(rawPitch-state.gazePitch)*.022,-.018,.012),blend=1-Math.exp(-dt*9);
    state.eyeX+=(eyeX-state.eyeX)*blend;state.eyeY+=(eyeY-state.eyeY)*blend;
    for(const item of this.workerAppearance?.gazeParts||[]){item.part.position.copy(item.base);item.part.position.x+=state.eyeX;item.part.position.y+=state.eyeY;}
    head.updateWorldMatrix(false,false);
  }
  fitRiggedStance(m,dt) {
    // Anticipate reaching the asphalt while the boots still stand in snow.
    // Lower the pelvis first; leg IK then bends the knees without losing support.
    const f=this.motionFrame;
    this.worker.updateWorldMatrix(true,false);
    // Slide the lip along the lane, draw it back under the load and swing
    // out toward the bank. The return stroke clears the fresh deposit.
    const side=-.064-.028*m.drive-.032*m.windup+.832*m.toss;
    const reach=.699+.135*m.drive+.101*m.reach+.018*m.windup+.433*m.lift-.256*m.toss;
    f.local.set(side,0,reach);
    if(!m.clearing){
      // Left hand keeps the butt. Sweep the lip around the outside of the
      // turning boots, then let it trail at a shallow angle to the path.
      const sway=m.swing*.043;
      const run=.334+.548*m.drag-.011*m.swing;
      const drift=.025*Math.sin(m.gait*1.76)*m.cadence;
      f.gripX=.134+.168*m.drag-.017*m.swing;
      f.gripZ=.365-.538*m.drag-sway;
      f.local.x=f.gripX-.198*(1-m.drag)+run*Math.sin(m.sweep)+drift;
      f.local.z=f.gripZ+run*Math.cos(m.sweep);
    }
    f.bottom.copy(f.local).applyMatrix4(this.worker.matrixWorld);
    const surface=this.groundAt(f.bottom.x,f.bottom.z);
    const pavement=-.25+this.pavementHeightAt(f.bottom.x,f.bottom.z);
    f.cut=m.cut;
    // Once airborne, smooth out small ridges underneath the moving lip.
    const flightBase=THREE.MathUtils.lerp(surface,pavement+.058,m.clearing?m.lift:0);
    const ground=THREE.MathUtils.lerp(flightBase,pavement,m.cut);
    const blend=1-Math.exp(-dt*(10+32*m.cut));
    this.shovelContactY=THREE.MathUtils.lerp(this.shovelContactY??ground,ground,blend);
    const weight=clamp(this.snowScoop.volume/.07,0,1);
    const height=m.clearing?m.lift*(.245+.067*m.toss-.029*weight*m.load):0;
    f.bottom.y=(m.clearing?this.shovelContactY:ground)+.005+height;
    f.bladeAnchor.copy(f.bottom);

    // The forward hand slides down for leverage and draws back for the release.
    f.gripSpacing=.277+.038*m.drive+.046*m.windup+.035*m.lift-.088*m.toss;
    this.armReach[1].length=1.3*workerShovelScale-f.gripSpacing;
    let needed=0;
    for(const arm of this.armReach){
      if(m.release&&arm===this.armReach[1])continue;
      arm.upper.getWorldPosition(f.a);arm.lower.getWorldPosition(f.b);arm.hand.getWorldPosition(f.end);
      const reach=f.a.distanceTo(f.b)+f.b.distanceTo(f.end)-.035,total=arm.length+reach-.068;
      const horizontal=(f.a.x-f.bottom.x)**2+(f.a.z-f.bottom.z)**2;
      needed=Math.max(needed,f.a.y-f.bottom.y-Math.sqrt(Math.max(.001,total*total-horizontal)));
    }
    const target=clamp(needed,0,.238),previous=this.shovelCrouch||0;
    this.shovelCrouch=Math.max(target,previous+(target-previous)*(1-Math.exp(-dt*8)));
    this.riggedWorkerRoot.position.y-=this.shovelCrouch;this.worker.updateWorldMatrix(true,false);
  }
  poseRiggedHands(t,walking,dt,clearing) {
    if(!this.motionFrame)return;const f=this.motionFrame,m=this.workerMotion?.stage?this.workerMotion:sampleWorkerMotion(t,this.workerRouteRange||7.5),tool=this.riggedShovel;
    const lift=m.lift,toss=m.toss;
    this.worker.updateWorldMatrix(true,false);this.worker.getWorldQuaternion(f.q);
    const cut = f.cut;
    let gripSpacing=f.gripSpacing;
    // The contact loop only moves the blade. Sample the arms once per pose.
    for (const arm of this.armReach) {
      arm.upper.getWorldPosition(arm.shoulder);
      arm.lower.getWorldPosition(f.b);
      arm.hand.getWorldPosition(f.end);
      arm.reach = arm.shoulder.distanceTo(f.b) + f.b.distanceTo(f.end) - .012;
    }
    f.bottom.copy(f.bladeAnchor);
    // Aim the butt ahead of the chest. The shaft stays rigid as the hip
    // turns toward the bank, even when the lip sweeps past the shoulder.
    const dx=(m.clearing?.134+.064*toss-.019*m.windup:f.gripX)-f.local.x;
    const dz=(m.clearing?.365-.086*m.drive-.025*m.windup-.095*lift:f.gripZ)-f.local.z;
    const shaft=1.3*workerShovelScale;
    // On deep snow, slide the lower mitten up before the elbow reaches full extension.
    const forward=this.armReach[1];
    const maxSpacing=shaft+forward.reach-forward.shoulder.distanceTo(f.bottom)-.022;
    gripSpacing=Math.min(gripSpacing,Math.max(.18,maxSpacing));
    forward.length=shaft-gripSpacing;
    f.y.set(dx,Math.sqrt(Math.max(.23,shaft*shaft-dx*dx-dz*dz)),dz).normalize().applyQuaternion(f.q);
    const bladeYaw=1.13*toss-.083*m.windup+m.sweep;
    const bladeCos=Math.cos(bladeYaw),bladeSin=Math.sin(bladeYaw);
    // Keep the rigid shaft inside both arms' reach. A carried blade also has
    // clearance over the actual edge of a drift, including its forward lip.
    for(let attempt=0;attempt<10;attempt++){
      for (const arm of this.armReach) {
        if(m.release&&arm===forward)continue;
        arm.unit.subVectors(arm.shoulder,f.bottom);
        const d = Math.max(arm.unit.length(),.001);
        arm.unit.multiplyScalar(1/d);
        arm.bound = clamp((d*d + arm.length**2 - arm.reach**2)/(2*d*arm.length),-1,.99999);
      }
      for(let pass=0;pass<8;pass++){
        let constrained=false;
        for(const arm of this.armReach){
          if(m.release&&arm===forward)continue;
          const dot=f.y.dot(arm.unit);
          if(dot>=arm.bound-1e-7)continue;
          constrained=true;
          f.capVector.copy(f.y).addScaledVector(arm.unit,-dot);if(f.capVector.lengthSq()<1e-8)f.capVector.set(1,0,0).addScaledVector(arm.unit,-arm.unit.x);f.capVector.normalize();f.y.copy(arm.unit).multiplyScalar(arm.bound).addScaledVector(f.capVector,Math.sqrt(Math.max(0,1-arm.bound*arm.bound))).normalize();
        }
        if(!constrained)break;
      }
      f.x.set(bladeCos,0,-bladeSin).applyQuaternion(f.q);f.x.addScaledVector(f.y,-f.x.dot(f.y)).normalize();f.z.crossVectors(f.x,f.y).normalize();
      let raise=0;
      // Match the lip to the pavement crossfall while cutting. The grip
      // remains fixed to the shaft and the socket absorbs the small roll.
      let roll=-(.51+.49*cut)*Math.atan2(f.x.y,workerShovelScale*f.y.y);
      if(!m.clearing){
        const x=f.x.x*bladeHalfWidth,z=f.x.z*bladeHalfWidth;
        const slope=(this.groundAt(f.bottom.x+x,f.bottom.z+z)-this.groundAt(f.bottom.x-x,f.bottom.z-z))/(2*bladeHalfWidth);
        roll=Math.atan2(clamp(slope,-.39,.39)-f.x.y,workerShovelScale*f.y.y);
      }
      this.scoopPivot.rotation.z=roll;
      const cos=Math.cos(roll),sin=Math.sin(roll)*workerShovelScale;
      for(const offset of lipSamples){
        const side=offset*cos,vertical=offset*sin;
        const edgeX=f.bottom.x+f.x.x*side+f.y.x*vertical;
        const edgeZ=f.bottom.z+f.x.z*side+f.y.z*vertical;
        const edgeY=f.bottom.y+f.x.y*side+f.y.y*vertical;
        const asphalt=-.25+this.pavementHeightAt(edgeX,edgeZ);
        const snowSurface=cut===1?asphalt:this.groundAt(edgeX,edgeZ);
        const edgeSurface=THREE.MathUtils.lerp(snowSurface,asphalt,cut);
        raise=Math.max(raise,edgeSurface+(m.clearing?.015-.011*cut:.005)-edgeY);
      }
      if(raise>.0001){f.bottom.y+=raise;continue;}break;
    }
    f.top.copy(f.bottom).addScaledVector(f.y,1.3*workerShovelScale);f.matrix.makeBasis(f.x,f.y,f.z);
    tool.position.copy(f.top);tool.quaternion.setFromRotationMatrix(f.matrix);tool.scale.set(1,workerShovelScale,1);
    // Both endpoints are in tool space. The lower flange follows the rolling
    // back of the scoop while the ferrule remains embedded in the handle.
    const socket=this.bladeSocket,pivot=this.scoopPivot;
    const span=this.socketDelta.set(0,.266,-.035).applyQuaternion(pivot.quaternion)
      .add(pivot.position).sub(this.socketTop);
    socket.position.copy(this.socketTop).addScaledVector(span,.5);
    socket.scale.y=span.length()+.015;
    socket.quaternion.setFromUnitVectors(f.up,span.normalize().negate());
    tool.updateMatrixWorld(true);
    this.shovelFrame.upperTarget.copy(f.top);this.shovelFrame.lowerTarget.copy(f.top).addScaledVector(f.y,-gripSpacing);
    if(this.riggedLowerGrip)this.riggedLowerGrip.position.y=-gripSpacing/workerShovelScale;
    const bend=f.armBend.set(.66-.14*m.drag,-.69-.12*m.drag,-.27-.18*m.drive-.22*toss-.39*m.drag).normalize().applyQuaternion(f.q);
    this.solveRiggedLimb(this.riggedBones.get('upperarml'),this.riggedBones.get('lowerarml'),this.riggedBones.get('handl'),this.shovelFrame.upperTarget,bend);
    if(m.release){
      // Swing from the shoulder opposite the stepping leg. The forearm
      // lags the shoulder a little as it changes direction.
      const reach=.051+.213*m.swing+.031*Math.sin(m.gait*2*Math.PI)*m.cadence;
      const drop=Math.sqrt((.431-.016*m.swing)**2-reach**2);
      f.target.set(-.104,-drop,reach).applyQuaternion(f.q).add(forward.shoulder);
      this.shovelFrame.lowerTarget.lerp(f.target,m.release);
    }
    bend.set(-.76,-.55+.47*m.release,-.32-.19*m.windup+.85*toss-.93*m.release).normalize().applyQuaternion(f.q);
    this.solveRiggedLimb(this.riggedBones.get('upperarmr'),this.riggedBones.get('lowerarmr'),this.riggedBones.get('handr'),this.shovelFrame.lowerTarget,bend);
    for(const side of ['l','r']){
      const hand=this.riggedBones.get('hand'+side),wrist=hand.parent;
      // Share shaft rotation with the forearm. The wrist-to-palm axis is
      // local Y, so this twist leaves the solved grip position in place.
      wrist.getWorldQuaternion(f.parentQ).invert();
      // Keep the palm wrapped around the shaft while the blade turns.
      f.groundQ.copy(tool.quaternion);
      if(m.release){
        if(side==='l')f.groundQ.multiply(f.delta.setFromAxisAngle(f.up,-m.sweep));
        else f.groundQ.slerp(f.worldQ.copy(f.q).multiply(f.delta.setFromAxisAngle(f.gazeRight,.22-.44*m.swing)),m.release);
      }
      const delta=f.delta.copy(f.parentQ).multiply(f.groundQ).multiply(f.worldQ.copy(hand.quaternion).invert());
      const norm=delta.y*delta.y+delta.w*delta.w;
      const twist=.55*(2*delta.y*delta.w)/Math.max(.01,norm);
      wrist.rotateY(twist);
      wrist.getWorldQuaternion(f.parentQ).invert();
      hand.quaternion.copy(f.parentQ.multiply(f.groundQ));
      hand.updateWorldMatrix(false,false);
    }
    this.shovelLift=lift;this.shovelToss=toss;this.updateWorkerGaze(m,dt);
  }
  updateRiggedFeet(motion, dt) {
    const f = this.motionFrame;
    this.worker.getWorldQuaternion(f.q);
    const bend = f.kneeBend.set(0, 0, 1).applyQuaternion(f.q);
    // Stance and torso use the same distance clock. The two feet share a
    // short interval of double support at each transfer of weight.
    const pivoting=motion.stage==='turn-right'||motion.stage==='turn-left';
    let sink=0;
    for(const foot of this.feet){
      const left=foot.side==='l',sign=left?1:-1;
      let travel,yaw=motion.yaw,swing;
      if(pivoting){
        // Only the swinging foot changes its planted heading. Three small
        // placements per foot avoid spinning on a fixed pair of boots.
        const start=motion.direction===1?motion.workStride:motion.returnStride;
        const end=motion.direction===1?motion.returnStride:motion.workStride;
        const lead=left===(motion.direction<0);
        const tick=motion.turnProgress*6-(lead?0:1);
        const step=Math.max(0,Math.min(2,Math.floor(tick/2)));
        swing=clamp(tick-2*step,0,1);
        const progress=(step+smoothstep(.025,.975,swing))/3;
        yaw=heading(motion.x,motion.direction)-motion.direction*Math.PI*progress;
        travel=.25*sign*THREE.MathUtils.lerp(start,end,progress);
      }else{
        const phase=(motion.gait+(left?0:.5))%1;
        swing=motion.clearing?clamp((phase-.533)/.434,0,1):clamp((phase-.558)/.416,0,1);
        travel=(.25-phase+smoothstep(0,1,swing))*motion.stride;
      }
      // Toe-off, clearance, then a gentler heel landing. Keep each support
      // point on the curved lane in world space while the body travels.
      const arc=Math.sin(Math.PI*swing);
      const rise=pivoting||motion.clearing
        ? (pivoting?.074:.062)*arc*arc*(1+.19*Math.cos(Math.PI*swing))
        : arc*(.043+.032*arc+.016*Math.cos(Math.PI*swing))*(left?.97:1.04);
      const localZ=foot.stanceZ+travel,localX=foot.stanceX+sign*arc*arc*(pivoting?.032:.011);
      const sin=Math.sin(yaw),cos=Math.cos(yaw);
      const x=motion.x+sin*localZ+cos*localX;
      const z=pivoting?motion.z+cos*localZ-sin*localX:routeZ(x)-sin*localX;
      foot.target.set(x,this.groundAt(x,z)+foot.soleHeight+rise,z);
      foot.yaw=yaw+sign*.068*motion.drag;
      foot.upper.getWorldPosition(f.a);
      const lateral=(x-f.a.x)**2+(z-f.a.z)**2;
      const reachY=Math.sqrt(Math.max(.0001,(foot.maxReach-.006)**2-lateral));
      sink=Math.max(sink,f.a.y-foot.target.y-reachY);
      foot.lift=rise;
      foot.roll=arc*Math.cos(Math.PI*swing)*(pivoting?.25:motion.clearing?.61:1.09);
    }

    // Lower the pelvis before solving either knee, so the second leg cannot
    // pull the first one off an uneven patch of ground.
    const state = this.riggedMotion;
    state.sink = Math.max(sink, (state.sink || 0) * Math.exp(-dt * 12));
    this.riggedWorkerRoot.position.y -= state.sink;
    for (const foot of this.feet) {
      const {x,z} = foot.target, e = .09;
      this.solveRiggedLimb(foot.upper, foot.lower, foot.bone, foot.target, bend);
      f.groundNormal.set(this.groundAt(x-e,z)-this.groundAt(x+e,z), 2*e,
        this.groundAt(x,z-e)-this.groundAt(x,z+e)).normalize();
      f.groundQ.setFromUnitVectors(f.up, f.groundNormal);
      f.worldQ.setFromAxisAngle(f.up,foot.yaw).multiply(foot.flatQ).premultiply(f.groundQ);
      foot.bone.parent.getWorldQuaternion(f.parentQ).invert();
      foot.bone.quaternion.copy(f.parentQ.multiply(f.worldQ));
      foot.bone.rotateX(.31 * foot.roll);
      foot.bone.updateWorldMatrix(false, false);
      f.end.copy(foot.soleOffset).applyMatrix4(foot.bone.matrixWorld);
      this.soleShadows.value[foot.side==='l'?0:1].set(f.end.x,f.end.z,.47*(1-smoothstep(0,.09,foot.lift)));
      if (foot.lift > .025) foot.canPlant = true;
      if (foot.canPlant && foot.lift < .006 && motion.turn < .2) {
        foot.canPlant = false;
        this.registerFootprint(foot, motion);
      }
    }
  }

  // Snow thrown across a strip boundary also changes the adjacent slope.
  keepSnowActive(firstRow,lastRow) {
    this.activeSnowBands.fill(1,Math.max(0,Math.floor((firstRow-1)/17)),Math.floor((lastRow+1)/17)+1);
  }
  updateSnowBand(band,t) {
    const start=band*17*233;
    const times=this.snowBandTimes;
    if(!this.activeSnowBands[band] && times[band]>this.snowStableFrom && t>=times[band]){
      times[band]=t;
      return start;
    }
    const end=Math.min(start+17*233,this.terrainBaseHeights.length);
    this.updateTerrainRegion(null,start,end,t,t-times[band]);
    times[band]=t;
    // Finish one last pass over border normals after all neighbours have reached the cap.
    if(this.snowStableFrom===Infinity && t>=this.snowFullAt && Math.min(...times)>=this.snowFullAt){
      this.snowStableFrom=t;
    }
    return end;
  }
  updateTerrainRegion(indices,start,end,t,elapsed) {
    const {position,normal}=this.terrainGeometry.attributes;
    const p=position.array,n=normal.array,mask=this.terrainSmoothMask;
    const packed=this.terrainPacked,snow=this.terrainAccumulation,rates=this.terrainSnowRates;
    const deposits=this.terrainDeposits,prints=this.terrainImpressions;
    const clearAt=this.pathColumns.clear,settle=Math.exp(-elapsed*.002);
    const colors=indices?this.terrainTargetColors:this.terrainColors;
    for(let k=start;k<end;k++){
      const i=indices?indices[k]:k;
      if(!indices && mask[i])continue;
      const clear=clearAt[i%233]*this.terrainLaneCore[i];
      packed[i]=clear;
      deposits[i]*=settle;
      snow[i]=Math.min(.18,t*rates[i]);
      prints[i]=Math.max(0,prints[i]-elapsed*rates[i]*.33);
      const natural=this.terrainBaseHeights[i]+snow[i]-prints[i];
      const height=natural+(this.terrainPavement[i]-natural)*clear+deposits[i]*(1-clear);
      if(indices)this.terrainTargetHeights[i]=height;
      else p[i*3+1]=height;
    }
    // The path already has normals from the previous smoothing step.
    const computeSlope=!indices||!this.hasRendered,stride=233*3;
    for(let k=start;k<end;k++){
      const i=indices?indices[k]:k;
      if(!indices && mask[i])continue;
      const j=i*3,y=p[j+1];
      if(computeSlope){
        const column=i%233;
        const left=column===0?0:3,right=column===232?0:3;
        const back=i<233?0:stride,front=i>=264*233?0:stride;
        const dx=(p[j+1+right]-p[j+1-left])*(left&&right?2:4);
        const dz=(p[j+1+front]-p[j+1-back])*(back&&front?2:4);
        const length=1/Math.sqrt(dx*dx+1+dz*dz);
        n[j]=-dx*length;
        n[j+1]=length;
        n[j+2]=-dz*length;
      }
      const slope=clamp((1-n[j+1])*.42,0,.25),compact=packed[i];
      const deposit=deposits[i]*(1-clearAt[i%233]*this.terrainLaneCore[i]);
      const spray=Math.fround(deposit),berm=Math.fround(clamp(deposit/.16,0,1));
      const occlusion=this.snowOcclusion[i];
      const shadow=occlusion+clamp((.055-y)*.68,0,.06)+slope+berm*.075+Math.min(1,prints[i]/.017)*.055;
      const r=WINTER_LIGHTING.snowR-shadow+berm*.045+spray*.04+snow[i]*.045;
      const g=WINTER_LIGHTING.snowG-shadow*.86+berm*.06+spray*.035+snow[i]*.04;
      const b=WINTER_LIGHTING.snowB-occlusion*.69-slope*.4+berm*.075+spray*.03+snow[i]*.025;
      const asphalt=(.78+this.terrainAsphaltGrit[i])*compact;
      colors[j]=r*(1-compact)+asphalt;
      colors[j+1]=g*(1-compact)+asphalt;
      colors[j+2]=b*(1-compact)+asphalt;
    }
  }
  smoothTerrain(dt) {
    const indices=this.terrainSmoothIndices;
    if(!indices?.length)return;
    const {position:p,normal:n,color:c,winterCleared:clearAttribute}=this.terrainGeometry.attributes;
    const pos=p.array,norm=n.array,colors=c.array,blend=1-Math.exp(-dt*12);
    const heights=this.terrainTargetHeights,target=this.terrainTargetColors,clear=clearAttribute.array;
    for(let k=0;k<indices.length;k++){
      const i=indices[k],j=i*3;
      pos[j+1]+=(heights[i]-pos[j+1])*blend;
      clear[i]+=(this.terrainPacked[i]-clear[i])*blend;
      colors[j]+=(target[j]-colors[j])*blend;
      colors[j+1]+=(target[j+1]-colors[j+1])*blend;
      colors[j+2]+=(target[j+2]-colors[j+2])*blend;
    }
    const stride=233*3;
    for(let k=0;k<indices.length;k++){
      const j=indices[k]*3;
      const dx=(pos[j+4]-pos[j-2])*2;
      const dz=(pos[j+1+stride]-pos[j+1-stride])*2;
      const length=1/Math.sqrt(dx*dx+1+dz*dz);
      norm[j]=-dx*length;
      norm[j+1]=length;
      norm[j+2]=-dz*length;
    }
    const first=indices[0],count=indices[indices.length-1]-first+1;
    for(const attribute of [p,n,c]){
      attribute.clearUpdateRanges();
      if(attribute===c && this.uploadAllSnowColors){
        this.uploadAllSnowColors=false;
        continue;
      }
      attribute.addUpdateRange(first*3,count*3);
      if(this.uploadSnowTo>this.uploadSnowFrom)attribute.addUpdateRange(this.uploadSnowFrom*3,(this.uploadSnowTo-this.uploadSnowFrom)*3);
      attribute.needsUpdate=true;
    }
    this.uploadSnowFrom=this.uploadSnowTo=0;
    clearAttribute.clearUpdateRanges();clearAttribute.addUpdateRange(first,count);clearAttribute.needsUpdate=true;
  }
  makeFireworkPool() {
    // One draw call for the rockets, their wakes and the entire display.
    // Lift, smoke and ignition, then one head, up to 9 segments and 8 cinders per star.
    const capacity = 16 * (112 + 108 * 18 + 16 * 8);
    this.fireworkPixels = {value: new THREE.Vector2()};
    this.fireworkGeo = new THREE.BufferGeometry();
    for (const [name, size] of [['position',3],['color',3],['winterVelocity',3],['winterTiming',4],['winterPhysics',4]]) {
      const attribute = new THREE.BufferAttribute(new Float32Array(capacity * size), size);
      this.fireworkGeo.setAttribute(name, attribute.setUsage(THREE.DynamicDrawUsage));
    }
    // Exercise the particle shader on the initial frame. The zero-life slot
    // clips before projection and is disabled immediately after the draw.
    this.fireworkGeo.setDrawRange(0, 1);
    this.fireworkTime = {value: 0};
    const material = new THREE.PointsMaterial({
      vertexColors: true, size: .11, transparent: true,
      depthWrite: false, blending: THREE.AdditiveBlending, toneMapped: false,
    });
    material.name = 'firework-embers';
    material.onBeforeCompile = shader => {
      shader.uniforms.winterFireworkTime = this.fireworkTime;
      shader.uniforms.fireworkPixels = this.fireworkPixels;
      shader.uniforms.powderNoise = this.skyUniforms.noiseMap;
      shader.uniforms.burstLight = this.skyUniforms.shellFlash;
      shader.uniforms.burstPoint = this.skyUniforms.shellPosition;
      shader.uniforms.burstTint = this.skyUniforms.shellColor;
      shader.vertexShader = `
uniform float winterFireworkTime, burstLight;
uniform vec2 fireworkPixels;
uniform vec3 burstPoint, burstTint;
attribute vec3 winterVelocity;
attribute vec4 winterTiming;
attribute vec4 winterPhysics;
varying vec3 vFireworkAppearance;
varying vec2 vFireworkAxis;
varying vec2 vFireworkLine;
` + shader.vertexShader.replace('#include <begin_vertex>', `#include <begin_vertex>
// Timing is relative to the beginning of the current show.
float age = winterFireworkTime - winterTiming.x - winterTiming.z;
float life = winterTiming.y;
// Most slots belong to another shell. Clip them before trajectory and projection.
if (age < 0.0 || age >= life) {
  gl_Position = vec4(2.0, 2.0, 2.0, 1.0);
  gl_PointSize = 1.0;
  return;
}
// Kinds: ascending shell, hot star, ignition, trail segment, smoke, loose cinder.
float flight = age;
float drag = max(.001, winterPhysics.x);
float kind = winterPhysics.z;
float progress = flight / life;
float fade = 1.0;
vec3 direction = vec3(0.0, 1.0, 0.0);
if (kind < .5) {
  // quadratic climb with a sideways arc that returns to zero at the apex
  transformed += winterVelocity * progress;
  transformed.y += winterPhysics.y * progress * (1.0 - progress);
  transformed.x += winterPhysics.w * 4.0 * progress * (1.0 - progress);
  direction = winterVelocity + vec3(winterPhysics.w * 4.0, winterPhysics.y, 0.0) * (1.0 - 2.0 * progress);
  fade *= 1.0 - smoothstep(.90, 1.0, progress) * step(.001, winterTiming.z);
} else if (kind > 3.5 && kind < 4.5) {
  transformed += winterVelocity * (1.0-exp(-drag*age))/drag;
  transformed += vec3(.34,.16,.03)*age;
  vec3 offset = transformed - burstPoint;
  float scatter = burstLight / (1.0 + .28*dot(offset,offset));
  vColor.rgb = vec3(.115,.132,.169) + vColor.rgb * exp(-age*2.7) + burstTint*scatter*.95;
  fade = smoothstep(0.0,.13,age)*(1.0-smoothstep(.22,1.0,progress));
} else if (kind < 1.5 || kind > 2.5) {
  float decay = exp(-drag*flight);
  transformed += winterVelocity * (1.0-decay)/drag;
  transformed.y -= .5 * winterPhysics.y * flight * flight;
  direction = winterVelocity * decay - vec3(0.0,winterPhysics.y*flight,0.0);
  fade *= 1.0-smoothstep(.42,1.0,progress);
  if (kind < 1.5) {
    float flicker = sin(24.0*age+winterPhysics.w)*sin(13.0*age+1.6*winterPhysics.w);
    fade *= mix(1.0,.73+.5*flicker,smoothstep(.29,.92,progress));
    vColor.rgb = mix(vColor.rgb,vec3(8.5,6.9,4.7),.64*exp(-age*15.0));
  } else if (kind > 4.5) {
    float spark = max(0.0,sin(age*36.0+winterPhysics.w));
    fade *= .24 + 1.62*spark*spark;
  }
} else {
  fade *= exp(-flight*14.0);
}
float cooling = smoothstep(.3,1.0,progress);
if (kind > .5 && kind < 1.5) vColor.rgb *= mix(vec3(1.0),vec3(1.0,.48,.20),cooling);
vFireworkAppearance = vec3(fade,kind,winterPhysics.w);
vec2 projected = (mat3(modelViewMatrix) * direction).xy;
vFireworkAxis = normalize(projected + vec2(.0001, .0001));
`).replace('gl_PointSize = size;', `gl_PointSize = size * winterTiming.w *
  (kind > 1.5 ? 1.0 + progress * .32 : 1.55 - progress * .32 * step(.5, kind)) * step(.001, fade);`).replace('#include <logdepthbuf_vertex>', `
// Each ribbon segment joins two samples of the same ballistic path.
// The point sprite covers their projected length including soft end caps.
vFireworkLine = vec2(0.0, 1.0);
if (kind > 3.5 && kind < 4.5) {
  gl_PointSize *= .34+1.25*sqrt(progress);
  vFireworkAxis = vec2(winterPhysics.w,progress);
} else if (kind > 2.5 && kind < 3.5) {
  float previous = max(0.0, flight - winterPhysics.w);
  vec3 tail = position + winterVelocity * (1.0 - exp(-drag * previous)) / drag;
  tail.y -= .5 * winterPhysics.y * previous * previous;
  vec4 back = projectionMatrix * modelViewMatrix * vec4(tail, 1.0);
  vec2 delta = (gl_Position.xy / gl_Position.w - back.xy / back.w) * fireworkPixels;
  float span = length(delta);
  float radius = clamp(size * winterTiming.w * scale / max(.1,gl_Position.w),.96,4.8);
  radius *= 1.0-.27*progress;
  gl_PointSize = span + 2.0 * radius;
  gl_Position.xy = (gl_Position.xy / gl_Position.w + back.xy / back.w) * .5 * gl_Position.w;
  vFireworkAxis = delta / max(.001, span);
  vFireworkLine = vec2(span, 2.0 * radius) / gl_PointSize;
  vFireworkAppearance.x *= smoothstep(.01,.58,span);
}
#include <logdepthbuf_vertex>`);
      shader.fragmentShader = 'uniform sampler2D powderNoise; varying vec3 vFireworkAppearance; varying vec2 vFireworkAxis; varying vec2 vFireworkLine;\n' + shader.fragmentShader
        .replace('#include <map_particle_fragment>', `#include <map_particle_fragment>
vec2 point = vec2(gl_PointCoord.x - .5, .5 - gl_PointCoord.y) * 2.0;
float longitudinal = dot(point, vFireworkAxis);
float transverse = dot(point, vec2(-vFireworkAxis.y, vFireworkAxis.x));
float kind = vFireworkAppearance.y;
float alpha;
if (kind > 3.5 && kind < 4.5) {
  float r2 = dot(point,point);
  if (r2 > 1.0) discard;
  vec2 uv = point*.011+vFireworkAxis.x*vec2(.132,.076)+vFireworkAxis.y*vec2(.009,-.007);
  float n = .54*texture2D(powderNoise,uv).r + .30*texture2D(powderNoise,uv*2.27).r
          + .16*texture2D(powderNoise,uv*5.31).r;
  alpha = .34*smoothstep(.23,.89,n)*(1.0-r2)*(1.0-r2);
} else if (kind > 2.5 && kind < 3.5) {
  float lateral = transverse / vFireworkLine.y;
  float line = max(0.0, 1.0 - lateral * lateral);
  float endFade = (abs(longitudinal) - vFireworkLine.x) / vFireworkLine.y;
  alpha = line * line * (.36 + .64 * line * line) * (1.0 - smoothstep(-.55,.55,endFade));
} else {
  float stretch = kind < 1.5 ? 2.8 : 1.0;
  float r2 = longitudinal * longitudinal + transverse * transverse * stretch;
  float falloff = max(0.0, 1.0 - r2);
  float skirt = falloff * falloff;
  float core = skirt * skirt;
  if (kind < 1.5) alpha = core*(.18+.82*core)+.085*skirt;
  else if (kind > 4.5) alpha = core*(.38+.62*core);
  else alpha = .42*core + .16*skirt;
}
diffuseColor.a *= alpha * vFireworkAppearance.x;
`);
    };
    material.customProgramCacheKey = () => 'nytree-firework-ribbons-v5';
    this.fireworkPoints = new THREE.Points(this.fireworkGeo, material);
    this.fireworkPoints.name = 'firework-rockets-and-embers';
    this.fireworkPoints.frustumCulled = false;
    this.fireworkPoints.onAfterRender = () => {
      if (!this.fireworkEnd) this.fireworkGeo.setDrawRange(0, 0);
      delete this.fireworkPoints.onAfterRender;
    };
    this.scene.add(this.fireworkPoints);
    this.ignitionColor = new THREE.Color(0xfff2da);
    this.fireworkLight = new THREE.PointLight(0xffd7a0, 0, 34, 2);
    this.fireworkLight.name = 'firework-flash';
    this.scene.add(this.fireworkLight);
    this.fireworkEvents = [];
    this.fireworkEnd = 0;
  }

  updateFireworks(t) {
    if (!this.fireworkEnd) return;
    const canvas = this.renderer.domElement;
    this.fireworkPixels.value.set(canvas.width*.5,canvas.height*.5);
    this.fireworkTime.value = t - this.fireworkStart;
    let strongest = 0;
    let litShell, flashHeat = 0;
    const {burstCenter,burstEnergy,burstCount}=this.shellLights;
    burstCount.value=0;
    let first = Infinity, last = 0;
    for (const shell of this.fireworkEvents) {
      if (t >= shell.start && t < shell.end) {
        first = Math.min(first, shell.first);
        last = Math.max(last, shell.last);
      }
      if (!shell.liftPlayed && t >= shell.start) {
        shell.liftPlayed = true;
        if (t < shell.time) this.options?.onFireworkCue?.('lift', shell);
      }
      const age = t - shell.time;
      if (age < 0) continue;
      if (!shell.burstPlayed) {
        shell.burstPlayed = true;
        this.options?.onFireworkCue?.('burst', shell);
      }
      // Keep neighbouring flashes alive independently through the coloured afterglow.
      const duration=shell.shape==='willow'?2.16:1.48;
      if(age>=duration)continue;
      if(burstCount.value<BURST_SLOTS){
        const index=burstCount.value++;
        const hot=Math.exp(-age*13);
        const burn=Math.exp(-age*2.08)*(1-smoothstep(duration*.64,duration,age));
        const split=Math.max(0,age-shell.crackle);
        const crackle=shell.shape==='crown'?split*5.7*Math.exp(-split*10):0;
        const output=(.57*hot+.49*burn+crackle)*shell.power/128;
        const p=shell.position,radius=shell.radius*(1-Math.exp(-age));
        burstCenter.value[index].set(p.x,p.y-.71*age*age,p.z,radius);
        burstEnergy.value[index].copy(shell.color).lerp(this.ignitionColor,.28*hot).multiplyScalar(output);
      }
      if(age>=.84)continue;
      // A short hot ignition gives way to the slower light of the burning stars.
      const heat = Math.exp(-age * 15);
      const flash = shell.power * (.62 * heat + .38 * Math.exp(-age * 3.8)) *
        (1 - smoothstep(.50, .84, age));
      if (flash > strongest) {
        strongest = flash;
        litShell = shell;
        flashHeat = heat;
      }
    }
    // The shells occupy contiguous runs in the shared point buffer.
    this.fireworkGeo.setDrawRange(last ? first : 0, last ? last - first : 0);
    this.fireworkLight.intensity = strongest;
    if (litShell) {
      const light = this.fireworkLight;
      light.position.copy(litShell.position);
      light.color.copy(litShell.color).lerp(this.ignitionColor, .32 * flashHeat);
      if (this.skyUniforms) {
        this.skyUniforms.shellPosition.value.copy(light.position);
        this.skyUniforms.shellColor.value.copy(light.color);
      }
    }
    if (this.skyUniforms) this.skyUniforms.shellFlash.value = strongest / 102;
    if (t >= this.fireworkEnd) {
      this.fireworkGeo.setDrawRange(0, 0);
      this.fireworkEvents.length = 0;
      this.fireworkEnd = 0;
      this.options?.onFireworkActivity?.(false);
    }
  }

  makeSnowSpray() {
    const capacity=84;
    this.snowSprayGeometry=new THREE.BufferGeometry();
    this.snowSprayPositions=new Float32Array(capacity*3);this.snowSprayColors=new Float32Array(capacity*3);
    this.snowSprayGeometry.setAttribute('position',new THREE.BufferAttribute(this.snowSprayPositions,3).setUsage(THREE.DynamicDrawUsage));
    this.snowSprayGeometry.setAttribute('color',new THREE.BufferAttribute(this.snowSprayColors,3).setUsage(THREE.DynamicDrawUsage));this.snowSprayGeometry.setDrawRange(0,0);
    this.snowSprayMaterial=new THREE.PointsMaterial({map:this.snowTexture,color:0xf2fbff,vertexColors:true,size:.065,transparent:true,opacity:.8,depthWrite:false,sizeAttenuation:true});
    this.snowSpray=new THREE.Points(this.snowSprayGeometry,this.snowSprayMaterial);this.snowSpray.frustumCulled=false;this.scene.add(this.snowSpray);
    this.snowSprayParticles=Array.from({length:capacity},()=>({p:new THREE.Vector3(),origin:new THREE.Vector3(),v:new THREE.Vector3(),born:0,life:0,max:1.5,mass:0,chunk:false,spin:0,size:1}));
    this.snowClumps=new THREE.InstancedMesh(new THREE.DodecahedronGeometry(1,0),new THREE.MeshStandardMaterial({color:WINTER_LIGHTING.snow,roughness:.98}),capacity);
    this.snowClumps.instanceMatrix.setUsage(THREE.DynamicDrawUsage);this.snowClumps.count=0;this.snowClumps.frustumCulled=false;this.scene.add(this.snowClumps);this.snowClumpDummy=new THREE.Object3D();
    this.snowBladeEdgeWorld=new THREE.Vector3();this.snowLoadWorld=new THREE.Vector3();this.previousSnowLoadWorld=new THREE.Vector3();this.lastSnowLoadTime=-1;
    this.snowScoop={key:-1,volume:0,fill:0,packets:0,previousX:0};
    this.loadVelocity=new THREE.Vector3();
    this.snowExit=new THREE.Vector3();
    this.sprayActive=false;this.snowTransport={scoops:0,launchedVolume:0,depositedVolume:0,landings:0};
  }
  // Add a scoop to the existing heightfield, never as a separate white object.
  // The small normalized brush only touches nearby grid cells on impact.
  depositSnow(x,z,volume,radiusX=.36,radiusZ=.28) {
    if(!this.terrainDeposits||volume<=0)return 0;
    const minX=clamp(Math.floor((x-radiusX*2+29)*4),0,232),maxX=clamp(Math.ceil((x+radiusX*2+29)*4),0,232);
    const minZ=clamp(Math.floor((z-radiusZ*2+33)*4),0,264),maxZ=clamp(Math.ceil((z+radiusZ*2+33)*4),0,264);
    let total=0;
    for(let row=minZ;row<=maxZ;row++)for(let column=minX;column<=maxX;column++){
      const dx=(-29+column*.25-x)/radiusX,dz=(-33+row*.25-z)/radiusZ;total+=Math.exp(-2*(dx*dx+dz*dz));
    }
    if(total<1e-8)return 0;
    this.keepSnowActive(minZ,maxZ);
    let placed=0;
    for(let row=minZ;row<=maxZ;row++)for(let column=minX;column<=maxX;column++){
      const i=row*233+column,dx=(-29+column*.25-x)/radiusX,dz=(-33+row*.25-z)/radiusZ;
      const height=volume*Math.exp(-2*(dx*dx+dz*dz))/(total*.0625),added=Math.min(height,Math.max(0,.34-this.terrainDeposits[i]));
      this.terrainDeposits[i]+=added;placed+=added*.0625;
    }
    return placed;
  }
  launchSnowPacket(born,packet,lag) {
    // Release the packed core first, then lighter crumbs. All velocities
    // include the measured motion of the tool at the instant of separation.
    const scoop=this.snowScoop;
    if(scoop.volume<.0001)return;
    if(packet===0)this.snowTransport.scoops++;
    const seed=scoop.key*37+packet*593+17+(this.snowSeed||0)*.0001;
    const weight=packet===0?.21:packet===1?.39:packet===2?.27:.13,chunks=packet===1?4:2;
    const v=this.loadVelocity,origin=this.snowExit.copy(this.snowLoadWorld).addScaledVector(v,-lag);
    const strength=clamp(-v.z,0,1.95);
    let count=0;
    for(const flake of this.snowSprayParticles){
      if(flake.life>0)continue;
      const i=count++,k=seed+i*6.17,core=i<chunks;
      // Spawn across the moving lip, in the blade's own coordinate frame.
      const side=(hash2(k,1)-.5)*bladeHalfWidth*1.48;
      flake.origin.copy(origin);
      if(this.riggedWorkerReady){
        const axis=this.scoopPivot.matrixWorld.elements;
        flake.origin.x+=side*axis[0];flake.origin.y+=side*axis[1];flake.origin.z+=side*axis[2];
      }else flake.origin.z+=side;
      flake.origin.y+=(hash2(k,2)-.5)*.054;
      const rise=1.36+.39*clamp(v.y,0,1.8)+.82*hash2(k,3)+.15*(1-packet/3);
      const spread=core?.57:1.03;
      flake.v.set(.17+.42*clamp(v.x,-.65,1)+(hash2(k,4)-.5)*spread,
        rise,-(1.49+.49*strength+.53*hash2(k,5))-.11*packet);
      if(!core)flake.v.x+=.047*this.wind.x;
      flake.born=born;flake.life=flake.max=1.5;flake.chunk=core;
      flake.spin=(hash2(k,6)-.5)*12;
      flake.size=(.77+.54*hash2(k,7))*Math.cbrt(scoop.volume/.035)*(.98-.09*packet);
      flake.mass=scoop.volume*weight*(core?.84/chunks:.16/(13-chunks));
      this.snowTransport.launchedVolume+=flake.mass;
      if(count===13)break;
    }
  }
  updateShovelingSnow(motion,t,dt) {
    if(!this.riggedWorkerReady&&!this.workerParts)return;
    const tool=this.riggedWorkerReady?this.riggedShovel:this.workerParts.shovel;
    if(!tool)return;
    if(!this.riggedWorkerReady)tool.updateMatrixWorld(true);
    const edge=this.snowBladeEdgeWorld,scoop=this.snowScoop;
    if(this.riggedWorkerReady)edge.setFromMatrixPosition(this.scoopPivot.matrixWorld);
    else edge.set(0,-1.2,.045).applyMatrix4(tool.matrixWorld);
    if(motion.stage==='return'&&Math.abs(edge.x-(scoop.lastDragX??Infinity))>.057){
      scoop.lastDragX=edge.x;
      if(this.groundAt(edge.x,edge.z)+.25-this.pavementHeightAt(edge.x,edge.z)>.012){
        this.snowTracks.stamp(edge.x,edge.z,bladeHalfWidth,.061,motion.yaw+motion.sweep,82);
      }
    }
    const key=motion.passIndex*1000+motion.index;
    if(motion.clearing&&key!==scoop.key){
      scoop.key=key;scoop.packets=0;scoop.volume=0;scoop.fill=0;
      scoop.previousX=edge.x;this.lastSnowLoadTime=-1;
    }
    if(motion.clearing&&motion.stroke<.526){
      const pavement=-.25+this.pavementHeightAt(edge.x,edge.z);
      const previous=this.cuttingFront;
      const from=previous?.pass===motion.passIndex?Math.max(previous.x,scoop.previousX):scoop.previousX;
      const advance=clamp(edge.x-from,0,.14);
      const contact=this.riggedWorkerReady?edge.y<pavement+.062:motion.cut>.84;
      if(contact&&advance>.00001){
        // Integrate the swept cross-section before the terrain starts to
        // settle. Retracting the scoop cannot collect the same strip twice.
        let depth=0;
        const x=edge.x-.5*advance;
        for(const offset of lipSamples){
          const z=edge.z+offset*.81;
          depth+=Math.max(0,this.groundAt(x,z)+.25-this.pavementHeightAt(x,z));
        }
        scoop.volume+=advance*(2*bladeHalfWidth)*depth/3;
        if(previous?.pass!==motion.passIndex)this.cuttingFront={pass:motion.passIndex,x:edge.x};
        else previous.x=edge.x;
      }
      scoop.previousX=edge.x;
    }
    const fill=motion.clearing?1-smoothstep(0,1,motion.unload):0;
    scoop.fill=fill*clamp(scoop.volume/.087,0,1);
    if(this.shovelSnowLoad){
      const mesh=this.shovelSnowLoad,scale=Math.cbrt(scoop.fill);
      mesh.scale.set(bladeHalfWidth*.89*scale,.234*scale,.159*scale);
      mesh.position.set(.042*motion.unload,-.356,.006+.065*motion.unload);
      mesh.visible=scale>.025;
      // Track a fixed patch just above the cutting edge; shrinking the
      // visible snow must not introduce a false downward release velocity.
      this.snowLoadWorld.set(0,.047,.049).applyMatrix4(this.scoopPivot.matrixWorld);
    }else this.snowLoadWorld.copy(edge);
    const gap=t-this.lastSnowLoadTime;
    if(this.lastSnowLoadTime>=0&&gap>0&&gap<.16){
      this.loadVelocity.subVectors(this.snowLoadWorld,this.previousSnowLoadWorld).multiplyScalar(1/gap).clampLength(0,4);
    }else if(gap!==0)this.loadVelocity.setScalar(0);
    if(motion.clearing&&scoop.volume>.0001){
      while(scoop.packets<4&&motion.unload>=(scoop.packets+.25)/4){
        const phase=throwStart+(throwEnd-throwStart)*(scoop.packets+.25)/4;
        const born=motion.passStart+motion.hold+(motion.index+phase)*strokeDuration;
        if(t-born<=.16){
          this.launchSnowPacket(born,scoop.packets,Math.max(0,t-born));
          this.sprayActive=true;
        }
        scoop.packets++;
      }
    }
    this.previousSnowLoadWorld.copy(this.snowLoadWorld);
    this.lastSnowLoadTime=t;
    if(!this.sprayActive)return;

    let sprayCount=0,clumpCount=0;
    for(const flake of this.snowSprayParticles){
      if(flake.life<=0)continue;
      const age=t-flake.born;flake.life=flake.max-age;
      flake.p.copy(flake.origin).addScaledVector(flake.v,age);flake.p.y-=4.905*age*age;
      const ground=this.groundAt(flake.p.x,flake.p.z);
      if(flake.p.y<=ground+.008){
        if(!flake.mass){flake.life=0;continue;}
        // Find the actual surface crossing within this frame, so landing and
        // deposition have the same position at different refresh rates.
        let low=Math.max(0,age-dt),high=age;
        for(let pass=0;pass<8;pass++){const a=(low+high)*.5,x=flake.origin.x+flake.v.x*a,z=flake.origin.z+flake.v.z*a,y=flake.origin.y+flake.v.y*a-4.905*a*a;if(y>this.groundAt(x,z)+.008)low=a;else high=a;}
        const hit=(low+high)*.5,x=flake.origin.x+flake.v.x*hit,z=flake.origin.z+flake.v.z*hit;
        this.snowTransport.depositedVolume+=this.depositSnow(x,z,flake.mass,.41,.345);
        this.snowTransport.landings++;
        flake.life=0;continue;
      }
      if(flake.life<=0)continue;
      const fade=smoothstep(0,.20,flake.life/flake.max);
      if(flake.chunk){
        const d=this.snowClumpDummy,size=.035*flake.size;d.position.copy(flake.p);d.rotation.set(age*flake.spin,age*flake.spin*.7,age*flake.spin*.4);d.scale.set(size*1.3,size*.72,size);d.updateMatrix();this.snowClumps.setMatrixAt(clumpCount++,d.matrix);
      }else{
        const i=sprayCount++;this.snowSprayPositions[i*3]=flake.p.x;this.snowSprayPositions[i*3+1]=flake.p.y;this.snowSprayPositions[i*3+2]=flake.p.z;
        this.snowSprayColors[i*3]=fade*.84;this.snowSprayColors[i*3+1]=fade*.92;this.snowSprayColors[i*3+2]=fade;
      }
    }
    this.sprayActive=sprayCount+clumpCount>0;
    this.snowClumps.count=clumpCount;if(clumpCount)this.snowClumps.instanceMatrix.needsUpdate=true;
    this.snowSprayGeometry.setDrawRange(0,sprayCount);
    if(sprayCount){this.snowSprayGeometry.attributes.position.needsUpdate=true;this.snowSprayGeometry.attributes.color.needsUpdate=true;}
  }
  launch() {
    const now = this.elapsed;
    if (this.disposed || this.motionPaused || this.contextLost || this.fireworkEnd) return [];
    const narrow = this.host.clientWidth < 700;
    const geometry = this.fireworkGeo;
    const {position, color, winterVelocity, winterTiming, winterPhysics} = geometry.attributes;
    const gold = new THREE.Color(0xffc77b);
    const warmWhite = new THREE.Color(0xffefd0);
    const emberColor = new THREE.Color();
    const velocity = new THREE.Vector3();
    const stationary = new THREE.Vector3();
    const release = new THREE.Vector3();
    const drift = new THREE.Vector3();
    const copper = new THREE.Color(0xff9b4e);
    const ringTiltAxis = new THREE.Vector3(.92, .39, 0).normalize();
    // Frame the shells from the neutral camera. They remain in world space
    // throughout the show, including while the viewer changes the angle.
    const view = new THREE.PerspectiveCamera(this.camera.fov, this.camera.aspect, .1, 90);
    view.position.set(0, 5.1, this.cameraDistance || 15.6);
    this.showLift = narrow ? 2.14 : 2.06;
    view.lookAt(0, 3 + this.showLift, 0);
    view.updateMatrixWorld(true);
    let index = 0;
    let duration = 0, shellEnd = 0;
    const emit = (origin, travel, birth, life, lag, size, drag, gravity, kind, phase, tint, intensity) => {
      position.setXYZ(index, origin.x, origin.y, origin.z);
      color.setXYZ(index, tint.r * intensity, tint.g * intensity, tint.b * intensity);
      winterVelocity.setXYZ(index, travel.x, travel.y, travel.z);
      winterTiming.setXYZW(index, birth, life, lag, size);
      winterPhysics.setXYZW(index, drag, gravity, kind, phase);
      shellEnd = Math.max(shellEnd, birth + life + lag);
      index++;
    };
    // Choreograph by burst time, so different climbs meet on the same beat.
    const palettes = [
      [0xffb842, 0x36baff, 0xff235c, 0x56ffbb, 0xb66aff],
      [0xffc65a, 0x8d78ff, 0xff409a, 0x25deff, 0xff5734],
      [0xffad35, 0x34ffbf, 0xff373f, 0x5e9aff, 0xf155de],
    ];
    this.showPalette = ((this.showPalette ?? -1) + 1) % palettes.length;
    const [amber, ice, rose, mint, violet] = palettes[this.showPalette];
    const mirror = this.showPalette === 1 ? -1 : 1;
    const shells = [];
    const cue = (time, x, y, shape, hue, scale, ascent, z) => {
      const compact = smoothstep(.47, 1.45, view.aspect);
      const biasedX = x * mirror * (.88 + compact * .12);
      const px = biasedX + rand(-.015, .015);
      const py = y + rand(-.016, .016) - (1 - compact) * .075;
      shells.push({x:px, y:py, z, shape, color:hue, scale, ascent, delay:time-ascent,
        power: 70 + scale * 65});
    };
    // Overture, two interleaved rings and a central chrysanthemum.
    cue(1.36, -.48, .53, 'willow', amber, 1.04, 1.30, -10);
    cue(1.93,  .41, .50, 'flower', ice, .94, 1.29, -9);
    cue(2.84,  .57, .50, 'ring', mint, .85, 1.17, -11);
    cue(3.06, -.54, .49, 'ring', rose, .86, 1.23, -11);
    cue(3.78,    0, .63, 'crown', violet, 1.02, 1.48, -13);
    // A travelling fan of smaller, shorter-lived shells.
    cue(4.71, -.68, .39, 'palm', ice, .65, 1.06, -9);
    cue(4.96, -.26, .55, 'palm', rose, .76, 1.19, -10);
    cue(5.21,  .25, .54, 'palm', mint, .77, 1.21, -10);
    cue(5.46,  .68, .40, 'palm', violet, .65, 1.08, -9);
    cue(6.42,  .41, .58, 'willow', amber, 1.04, 1.40, -12);
    cue(6.74, -.42, .55, 'crown', rose, 1.08, 1.45, -12);
    // Five overlapping bouquets, closing with a falling gold curtain.
    cue(7.72, -.68, .42, 'peony', mint, .72, 1.12, -10);
    cue(7.91,  .68, .43, 'peony', rose, .72, 1.15, -10);
    cue(8.15, -.35, .59, 'ring', violet, .86, 1.25, -11);
    cue(8.32,  .35, .56, 'ring', ice, .86, 1.24, -11);
    cue(8.73,    0, .49, 'willow', amber, 1.19, 1.48, -12);
    shells.sort((a,b) => a.delay - b.delay);
    for (const [shellIndex, shell] of shells.entries()) {
      const ray = new THREE.Vector3(shell.x, shell.y, .5)
        .unproject(view).sub(view.position);
      const target = view.position.clone().addScaledVector(ray, (shell.z - view.position.z) / ray.z);
      const origin = new THREE.Vector3(target.x * .53 + (shell.x > 0 ? 1.05 : -1.05), .20, target.z + .4);
      const travel = target.clone().sub(origin);
      const ascent = shell.ascent;
      const arc = travel.y*rand(.72,.89);
      const range = view.position.distanceTo(target);
      const apex = shell.delay + ascent;
      const tint = new THREE.Color(shell.color);
      const curve = (shell.x < 0 ? 1 : -1) * (narrow ? .21 : .46);
      shellEnd = 0;
      const event = {
        first: index,
        start: now + shell.delay, time: now + apex, position: target,
        delay: shell.delay, ascent, range, color: tint, power: shell.power,
        pan: clamp(shell.x * 1.25, -.95, .95),
        shape: shell.shape, variant: shellIndex % 3,
        gain: shell.scale * .73, pitch: rand(.91, 1.08) / Math.sqrt(shell.scale),
      };
      // Wake particles leave the same curved path as the ascending shell.
      for (let k = 0; k < 14; k++) {
        const wake = k / 14;
        emit(origin, travel, shell.delay, ascent, k * .013,
          k === 0 ? 5.3 : 2.5 - wake, 0, arc, 0, curve,
          k === 0 ? warmWhite : gold, k === 0 ? 6.2 : 3.2 - 2.2 * wake);
      }
      for (let k = 0; k < 42; k++) {
        const u = (k + Math.random()) / 42, bend = u * (1 - u);
        release.copy(origin).addScaledVector(travel, u);
        release.x += 4 * curve * bend;
        release.y += arc * bend;
        const phase = 2.39996 * k + shellIndex * 1.7;
        drift.copy(travel).multiplyScalar(.13 / ascent);
        drift.x += .13 * 4 * curve * (1 - 2 * u) / ascent + .52 * Math.cos(phase);
        drift.y += .13 * arc * (1 - 2 * u) / ascent;
        drift.z += .46 * Math.sin(phase);
        emit(release, drift, shell.delay + u * ascent, .64 + .13 * Math.cos(phase),
          0, rand(1.65,2.52), 1.12, 2.4, 1, phase, k % 3 === 0 ? copper : gold, 3.8);
        if(k%3===0){
          drift.multiplyScalar(.21);
          emit(release,drift,shell.delay+u*ascent,1.67,0,rand(10,18),1,0,4,phase,gold,.16);
        }
      }
      emit(target, stationary, apex, .34, 0, 48, 0, 0, 2, 0, tint, 1.9);
      emit(target, stationary, apex, .22, 0, 12, 0, 0, 2, 0, warmWhite, 11);
      const willow = shell.shape === 'willow', palm = shell.shape === 'palm';
      const flower = shell.shape === 'flower';
      const ring = shell.shape === 'ring', crown = shell.shape === 'crown';
      const rays = palm ? 45 : narrow ? 68 : ring ? 88 : 108;
      const segments = narrow ? 6 : willow ? 9 : 7;
      // Size in screen space, then convert to world units at the actual depth.
      const halfHeight = (view.position.z - target.z) * Math.tan(view.fov * Math.PI / 360);
      const spread = shell.scale * halfHeight * Math.min(1, view.aspect * .91);
      event.radius=spread*(palm?.48:.60);
      const rotation = rand(0, Math.PI * 2);
      // The drifting powder remains after the stars burn out and catches the next flash.
      const puffs = narrow ? 10 : 18;
      for(let j=0;j<puffs;j++){
        const angle=rotation+j*2.399963;
        const speed=spread*rand(.06,.41);
        drift.set(Math.cos(angle)*speed,Math.sin(angle)*speed,rand(-.8,.8));
        emit(target,drift,apex,rand(2.42,3.54),0,rand(32,56)*shell.scale,1.46,0,4,angle,tint,.64);
      }
      const coreCount = Math.floor(rays * (ring ? .32 : .22));
      const outerCount = rays - coreCount;
      for (let j = 0; j < rays; j++) {
        const inner = j >= outerCount;
        const i = inner ? j - outerCount : j, count = inner ? coreCount : outerCount;
        const u = (i + .5) / count;
        let angle = rotation + 2.399963 * i;
        let speed, life, drag, gravity;
        if (flower && !inner) {
          // Six broad, irregular lobes with real depth.
          const y=1-2*u, r=Math.sqrt(1-y*y);
          velocity.set(Math.cos(angle)*r,y,Math.sin(angle)*r);
          const petal=.5+.5*Math.cos(6*Math.atan2(y,velocity.x)+rotation);
          speed = .47+.14*petal;
          drag = .93; gravity = 1.45;
          life = rand(1.38,1.87)+.15*petal;
          emberColor.copy(tint).lerp(warmWhite,.12*petal);
        } else if (ring && !inner) {
          // A pair of oppositely inclined, colour-banded rings.
          angle = Math.PI * 2 * u;
          velocity.set(Math.cos(angle), Math.sin(angle), 0)
            .applyAxisAngle(ringTiltAxis, shell.x < 0 ? -.69 : .69);
          speed = rand(.52,.56);
          drag = .87; gravity = 1.18;
          life = rand(1.46, 1.74);
          emberColor.copy(tint).lerp(warmWhite, .09 * (1 + Math.cos(6 * angle + rotation)));
        } else {
          let y = 1 - (willow && !inner ? 1.49 : 2) * u;
          if (palm && !inner) {
            // Three sparks per broad frond, with slight variation in depth.
            angle = Math.floor(i / 3) * 2.399963 + rotation + rand(-.055,.055);
            y = .18 + .8 * (1 - Math.floor(i / 3) * 3 / count) + rand(-.035,.015);
          }
          const r = Math.sqrt(1 - y * y);
          velocity.set(Math.cos(angle) * r, y, Math.sin(angle) * r);
          speed = inner ? rand(.16,.24) : willow ? rand(.55,.69) : palm ? rand(.60,.71) : rand(.58,.68);
          drag = willow ? .96 : 1.06;
          gravity = willow ? 1.89 : palm ? 2.65 : 1.34;
          life = inner ? rand(.89,1.19) : willow ? rand(2.21,2.96) : palm ? rand(1.22,1.54) : rand(1.55,1.93);
          emberColor.copy(inner ? (ring || crown ? gold : warmWhite) : tint);
          if (willow) emberColor.lerp(copper,rand(.06,.41));
          else if (!inner && i%8===0) emberColor.lerp(warmWhite,rand(.12,.35));
        }
        // A fast initial expansion gives way to drag, then gravity takes over.
        velocity.multiplyScalar(speed * spread);
        const width = (narrow ? 1.29 : 1) * rand(.84,1.18);
        const tails = inner ? 2 : segments;
        const trail = inner ? .155 : willow ? .84 : palm ? .49 : ring ? .19 : .39;
        const stepTime = trail * rand(.85,1.11) / tails;
        const brightness = rand(6.7,10.8);
        emit(target,velocity,apex,life,0,width*2.88,drag,gravity,1,angle,emberColor,brightness);
        for (let k=0;k<tails;k++) {
          const strength=1-k/tails;
          emit(target,velocity,apex,life,k*stepTime,width*(.32+.73*strength),drag,gravity,3,stepTime,
            emberColor,(ring?.93:1.55)*strength*strength);
        }
        // Shed hot grains along the trajectory. Their higher drag leaves them behind the head.
        if (!inner){
          const grains=willow ? 8 : palm ? 6 : ring ? 2 : 4;
          for(let k=0;k<grains;k++){
            const birth=life*(.08+.77*(k+Math.random())/grains);
            const damping=Math.exp(-drag*birth);
            release.copy(target).addScaledVector(velocity,(1-damping)/drag);
            release.y-=.5*gravity*birth*birth;
            drift.copy(velocity).multiplyScalar(damping*rand(.28,.61));
            drift.x+=rand(-.25,.42);
            drift.y+=rand(-.28,.25)-gravity*birth*.48;
            drift.z+=rand(-.3,.3);
            emit(release,drift,apex+birth,rand(.26,willow?.85:.57),0,width*rand(1.13,2.1),
              2.58,2.15,5,rand(0,6.28),k%4===0?warmWhite:gold,rand(2.4,6.8));
          }
        }

        if (inner || i % (crown ? 6 : 3) !== 1) continue;
        // Secondary breaks start at the moving tip, inheriting its momentum.
        const detach = life * (crown ? .45 : rand(.46,.69));
        event.crackle = Math.min(event.crackle ?? Infinity,detach);
        const damping = Math.exp(-drag * detach);
        release.copy(target).addScaledVector(velocity, (1 - damping) / drag);
        release.y -= .5 * gravity * detach * detach;
        const offspring = crown ? 8 : willow || palm ? 3 : 1;
        for (let n = 0; n < offspring; n++) {
          const a = angle + n * Math.PI * 2 / offspring;
          drift.copy(velocity).multiplyScalar(damping);
          drift.y -= gravity * detach;
          drift.multiplyScalar(crown ? .45 : .72);
          const kick = crown ? spread * .17 : palm ? spread * .13 : .33;
          drift.x += kick * Math.cos(a);
          drift.y += kick * Math.sin(a);
          drift.z += kick * .4 * Math.sin(a * 2);
          emit(release, drift, apex + detach, rand(.72,1.14), 0, width * rand(1.45,2.22),
            1.12, 2.62, 1, a, crown || willow ? gold : warmWhite, 5);
        }
      }
      event.last = index;
      event.end = now + shellEnd;
      duration = Math.max(duration, shellEnd);
      this.fireworkEvents.push(event);
    }
    geometry.setDrawRange(0, index);
    for (const attribute of Object.values(geometry.attributes)) {
      attribute.clearUpdateRanges();
      attribute.addUpdateRange(0, index * attribute.itemSize);
      attribute.needsUpdate = true;
    }
    this.fireworkStart = now;
    this.fireworkEnd = now + duration;
    this.fireworkTime.value = 0;
    this.options?.onFireworkActivity?.(true);
    return this.fireworkEvents.slice();
  }

  layoutMoon(w,h) {
    // Pick a fixed celestial bearing for the resting view. Translating the
    // camera must never move the moon relative to the stars.
    const reference=new THREE.PerspectiveCamera(this.camera.fov,w/h,.1,90);
    reference.position.set(0,5.1,this.cameraDistance);
    reference.lookAt(0,3,0);
    reference.updateMatrixWorld(true);
    const compact=w/h<1.28||w<990;
    const x=compact ? (w/h<.65?.54:.32) : -.34;
    const y=h<415?.727:compact?.67:.74;
    this.skyUniforms.moonDirection.value.set(x,y,.5)
      .unproject(reference).sub(reference.position).normalize();
  }
  fitWorkerRoute() {
    // Keep the ends just inside the camera's field at pavement depth.
    const halfWidth = (this.cameraDistance - routeBaseZ) * Math.tan(THREE.MathUtils.degToRad(this.camera.fov * .5)) * this.camera.aspect;
    const range = clamp(Math.round((halfWidth - .25) * 4) / 4, 2, 7.5);
    if (range === this.workerRouteRange) return;
    const previous = this.workerMotion;
    this.workerRouteRange = range;
    if (!previous?.stage) return;
    const next = sampleWorkerMotion(0,range);
    const oldReturn = previous.cycleDuration - previous.clearDuration - 4.8;
    const newReturn = next.cycleDuration - next.clearDuration - 4.8;
    const phase = this.elapsed - previous.passStart - previous.hold;
    let mapped = phase;
    if (previous.clearing) mapped = phase * next.clearDuration / previous.clearDuration;
    else if (previous.stage === 'return') {
      mapped = next.clearDuration + 2.4 + (phase-previous.clearDuration-2.4)*newReturn/oldReturn;
    } else if (previous.stage === 'turn-left') mapped += next.cycleDuration - previous.cycleDuration;
    else mapped += next.clearDuration - previous.clearDuration;
    if(previous.hold>0&&previous.hold<recoveryTime)mapped=next.impact+previous.hold;
    else if(mapped>=next.impact)mapped+=recoveryTime;
    this.routeTimeOffset = previous.passIndex*next.cycleDuration + mapped - this.elapsed;
    // Rebase immediately in case multiple resize events arrive before the next frame.
    sampleWorkerMotion(this.elapsed+this.routeTimeOffset,range,previous);
    previous.passStart-=this.routeTimeOffset;
    this.cuttingFront = null;
    this.shovelContactY = undefined;
    this.snowScoop.key = -1;this.snowScoop.fill=0;this.snowScoop.volume=0;
    this.breath?.puffs.forEach(puff=>{puff.born=-10;});
    this.lastSnowLoadTime = -1;

  }


  resize() { const w=Math.max(1,this.host.clientWidth),h=Math.max(1,this.host.clientHeight);this.camera.aspect=w/h;this.camera.updateProjectionMatrix();this.configureRenderResolution(w,h);this.renderer.setSize(w,h,false);this.composer?.setSize(w,h);this.staticPoseDirty=true;if(this.motionPaused)this.requestRender();this.cameraDistance=Math.max(h<420?18.5:15.6,3.2/Math.tan(THREE.MathUtils.degToRad(19.5))/this.camera.aspect);this.fitWorkerRoute();
    // Beyond this field of view the cropped framing boughs expose their supports.
    for (const part of this.foregroundBoughs) part.visible = w/h < 2.02;
    this.layoutCourtyard(w/h<1.14);
    this.clockTower.position.y=this.towerBase-(w<700&&w/h<.92?1.58:0);this.layoutGifts();this.layoutMoon(w,h);this.configureMoonLighting();if(this.snowSystems.length){const extent=Math.max(17,this.cameraDistance*Math.tan(THREE.MathUtils.degToRad(19.5))*this.camera.aspect+6);this.snowExtent=extent;if(this.snowExtentUniform)this.snowExtentUniform.value=extent;this.updateWeatherSurface(this.elapsed,true);} }
  followWorker(enabled) {
    // true tracks the worker, a one-based guest index opens a portrait.
    if(enabled)this.guestFocus=typeof enabled==='number'?this.portraits[enabled-1]:null;
    this.tracking=!!enabled;
    this.renderer.domElement.style.cursor=enabled&&this.guestFocus?'zoom-out':'';
    if(this.motionPaused)this.viewMix=enabled?1:0;
    this.staticPoseDirty=true;
    this.requestRender();
  }
  updateView(motion,dt) {
    const wide=this.wideCamera,c=this.camera;
    const travel=clamp((c.aspect-.31)*.86,.27,1);
    const distance=(this.cameraDistance||15.6)+this.storyZoom,orbit=.105*travel*Math.sin(this.elapsed*.032);
    const blend=1-Math.exp(-dt*3);
    this.pointer.lerp(this.pointerTarget,1-Math.exp(-dt*4));
    wide.x+=(Math.sin(orbit)*distance+this.pointer.x*.8*travel-wide.x)*blend;
    wide.z+=(Math.cos(orbit)*distance-wide.z)*blend;
    wide.y+=(5.1+this.pointer.y*.35-wide.y)*blend;
    if(this.motionPaused)wide.set(0,5.1,distance);
    this.viewMix=clamp(this.viewMix+(this.tracking?1:-1)*dt/.92,0,1);
    const k=smoothstep(0,1,this.viewMix),heading=Math.sin(motion.yaw);
    const closeDistance=Math.max(3.78,2.56/c.aspect);
    const level=this.groundAt(motion.x,motion.z);
    this.viewFloor+=(level-this.viewFloor)*(this.motionPaused?1:1-Math.exp(-dt*4));
    const aim=this.viewAim.set(motion.x+.135*heading,this.viewFloor+.887,motion.z);
    const track=this.closeCamera.set(aim.x+heading*.92+this.pointer.x*.58,
      this.viewFloor+1.39+this.pointer.y*.25,motion.z+closeDistance);
    if(!this.guestFocus&&k>0){
      const fall=gesture(motion.chase,0,.68,2.1,3.65);
      aim.x-=.65*fall;aim.y-=.28*fall;
      track.x-=1.4*fall;
      track.y+=1.46*fall;
      track.z+=.33*fall;
    }
    if(this.guestFocus===this.tree&&k>0){
      const size=this.tree.scale.x;
      const angle=.29*Math.sin(this.elapsed*.154)+.46*this.pointer.x;
      const height=3.63+.59*Math.sin(this.elapsed*.225)+1.85*this.pointer.y;
      const distance=size*(7.04+Math.max(0,.94-c.aspect)*3.1);
      aim.set(0,height*size,0);
      track.set(distance*Math.sin(angle),aim.y+.71*size,distance*Math.cos(angle));
    }else if(this.guestFocus?.fox!==undefined&&k>0){
      const {fox,mesh,running}=this.guestFocus;
      mesh.getWorldPosition(aim);
      const distance=((fox?1.99:1.82)+1.62*this.guestFocus.running)*mesh.scale.x*Math.max(1,(fox?.86:.55)/c.aspect);
      const baseAngle=(fox?-.53:.61)+.21*this.pointer.x+.06*Math.sin(this.elapsed*.41);
      // Follow from outside the ring so the fir cannot block the animal.
      const outward=Math.atan2(aim.x,aim.z);
      const angle=turnTo(baseAngle,outward+.26,running);
      aim.y-=mesh.position.y*running*.72;
      aim.y+=(fox?.51:.44)*mesh.scale.x;
      aim.x+=fox?.10:0;
      track.set(aim.x+distance*Math.sin(angle),aim.y+distance*(.16+.24*running+.1*this.pointer.y),
        aim.z+distance*Math.cos(angle));
    }else if(this.guestFocus&&k>0){
      const guest=this.guestFocus,small=guest===this.guests[2];
      guest.mesh.getWorldPosition(aim);
      aim.y+=small?.47:guest.seated?.84:.87;
      const span=small?2.14+this.rideClose*2.85:guest.seated?3.17:3.48;
      if(small){
        aim.x-=.66*this.rideClose*Math.cos(this.sled.rotation.y);
        aim.z+=.66*this.rideClose*Math.sin(this.sled.rotation.y);
      }
      const distance=span*Math.max(1,.83/c.aspect);
      const angle=this.courtyardPortrait?
        (small?.18:guest.seated?.165:-.16)+.055*this.pointer.x:
        (small?-.27:guest.seated?-.12:.38)+.17*this.pointer.x;
      track.set(aim.x+distance*Math.sin(angle),aim.y+distance*(.13+.065*this.pointer.y),
        aim.z+distance*Math.cos(angle));
    }
    c.position.copy(wide).lerp(track,k);
    // Ease the camera up during the first ascent and back with the last sparks.
    const lift = this.fireworkEnd ? this.showLift *
      smoothstep(0, 1.22, this.elapsed - this.fireworkStart) *
      smoothstep(0, 1.08, this.fireworkEnd - this.elapsed) : 0;
    c.lookAt(aim.x*k,3+(aim.y-3)*k+lift*(1-k),aim.z*k);
    for(const o of this.foregroundBoughs)o.visible=c.aspect<2.02&&k<.19;
    // A close camera circles the fir and can face back towards the village.
    const orbiting=k>0&&this.guestFocus?.running;
    const visibleRows=orbiting?264:clamp(Math.ceil((c.position.z+34)*4),1,264);
    this.terrainGeometry.setDrawRange(0,visibleRows*232*6);
    this.updateAtmosphere();
  }

  animate = () => {
    this.frame=0;if(this.disposed||this.contextLost||document.hidden)return;
    const now=performance.now();if(this.motionPaused&&this.hasRendered&&!this.staticPoseDirty){this.lastFrameTime=now;this.composer.render(0);return;}
    const frameMs=now-this.lastFrameTime;const dt=this.motionPaused?1/30:Math.min(frameMs/1000,.08);this.lastFrameTime=now;if(!this.motionPaused)this.elapsed+=dt;const t=this.elapsed;
    if(this.motionPaused){this.camera.position.set(0,5.1,this.cameraDistance||15.6);this.pointer.set(0,0);this.pointerTarget.set(0,0);}
    this.tree.rotation.y=.045*Math.sin(t*.19)+.012*Math.sin(t*.43); this.tree.position.y=-.04+Math.min(1,t/4)*.06; this.tree.scale.setScalar(this.host.clientWidth<620?.72:.9);this.canopyLayers.forEach((layer,i)=>{layer.scale.y=Math.max(.001,smoothstep(0,1,(t-i*.48)/.82));});this.glyphLayers.forEach((layer,i)=>{layer.scale.y=Math.max(.001,smoothstep(0,1,(t-i*.48-.1)/.82));});
    const routeRange=this.workerRouteRange;
    const motion=sampleWorkerMotion(t+this.routeTimeOffset,routeRange,this.workerMotion);
    const watching=this.fireworkEnd?smoothstep(.65,1.5,t-this.fireworkStart)*smoothstep(0,1.2,this.fireworkEnd-t):0;
    animateCourtyardGuests(this.guests,t,watching);
    for(const animal of this.animals)animateWoodlandGuest(animal,t,watching);
    this.playCourtyard(motion,t,watching);
    this.updateView(motion,dt);
    this.teaSteam.update(t,this.viewMix<.95||this.guestFocus===this.guests[1]||this.guestFocus===this.guests[2]);
    this.updateClockTower();this.updateStar(t);
    this.lanternLights?.forEach((light,i) => {
      light.intensity = 4.65 + .075 * Math.sin(t * 3.4 + i * 1.7) + .025 * Math.sin(t * 11 + i * 2.3);
      if (this.lanternPools) this.lanternPools.value[i].z = light.intensity * .0355;
    });
    this.updateGarland(t,dt);

    this.updateFireworks(t);this.updateSnow(t,dt);
    motion.passStart-=this.routeTimeOffset;
    const walkX=motion.x,walkZ=motion.z,walking=motion.speed>.02,columns=this.pathColumns;
    const cut=this.cuttingFront,clearFrontX=cut?.pass===motion.passIndex?cut.x:-Infinity;
    // The longest route and its two snow banks fit inside eight metres per side.
    for(let column=(29-8)*4;column<=(29+8)*4;column++){
      const x=-29+column*.25,inRoute=Math.abs(x)<=routeRange+.45;
      if(motion.clearing&&inRoute&&x<clearFrontX+.12){
        if(columns.pass[column]!==motion.passIndex){columns.pass[column]=motion.passIndex;columns.swept[column]=0;columns.clearedAt[column]=t;}
        const goal=Math.max(columns.swept[column],1-smoothstep(clearFrontX-.12,clearFrontX+.12,x));columns.swept[column]+=(goal-columns.swept[column])*(1-Math.exp(-dt*8));
      }
      if(columns.clearedAt[column]>=0){const refillStart=Math.max(columns.clearedAt[column]+4,motion.passStart+(columns.pass[column]-motion.passIndex)*motion.cycleDuration+motion.hold+motion.clearDuration*.84),age=Math.max(0,t-refillStart),cover=smoothstep(0,columns.refill[column],age);columns.clear[column]=columns.swept[column]*(1-cover);}
    }
    if(t-this.lastTerrainUpdate>=1/15-1e-6){
      const elapsed=Math.min(t-this.lastTerrainUpdate,.5);this.lastTerrainUpdate=t;
      this.updateTerrainRegion(this.terrainSmoothIndices,0,this.terrainSmoothIndices.length,t,elapsed);
    }
    // Spread the distant field across frames. Each band has its own clock so
    // deposit settling and snowfall follow scene time at any frame rate.
    const farStart=this.snowBand*17*233;
    let farEnd=farStart;
    if(t>=this.nextSnowBand || this.motionPaused){
      if(this.motionPaused){
        for(let band=0;band<this.snowBandTimes.length;band++)this.updateSnowBand(band,t);
        this.uploadSnowFrom=0;this.uploadSnowTo=this.terrainBaseHeights.length;
      }else{
        farEnd=this.updateSnowBand(this.snowBand,t);
        this.uploadSnowFrom=farStart;this.uploadSnowTo=farEnd;
      }
      this.snowBand=(this.snowBand+1)%this.snowBandTimes.length;
      const interval=.5/this.snowBandTimes.length;
      this.nextSnowBand=this.motionPaused?t+interval:Math.max(t-interval,this.nextSnowBand+interval);
    }
    this.smoothTerrain(dt);
    this.supportSnowGuest(dt);
    // Solve shovel contact and feet in the level frame, then tilt both together.
    this.slip.position.setScalar(0);
    this.slip.quaternion.identity();
    this.worker.position.x=walkX;this.worker.position.z=walkZ;
    const workerGround=this.groundAt(walkX,walkZ)+.02;
    this.worker.position.y+=(workerGround-this.worker.position.y)*(1-Math.exp(-dt*15));
    this.worker.rotation.y=motion.yaw;
    if(this.workerFallback){
    const gait=t*4.4,shovelStroke=t*Math.PI*2/2.8,strokeLift=.5+.5*Math.sin(shovelStroke);if(!this.riggedMotion)this.shovelLift=strokeLift;
    this.workerParts.arms.forEach((a,i)=>{const side=i===0?-1:1,sway=Math.sin(gait+i*Math.PI);a.rotation.z=-side*(.34+(walking?.055:.035)*sway);a.rotation.x=walking?-.32+.08*sway:-.4-.035*Math.sin(shovelStroke+i*.7);});
    this.workerParts.armForearms.forEach((a,i)=>{const phase=shovelStroke+i*.55,bend=i===0?.92+.1*Math.sin(phase):-.16-.08*Math.sin(phase);a.rotation.z=walking?(i===0?.84+.08*Math.sin(gait):-.12-.06*Math.sin(gait+1)):bend;a.rotation.x=walking?-.25+.07*Math.sin(gait+i*Math.PI):-.34-.1*strokeLift;});
    this.workerParts.legs.forEach((l,i)=>{l.rotation.z=walking?(i?1:-1)*.5*Math.sin(gait):.06*Math.sin(shovelStroke);});
    this.workerParts.legShins.forEach((l,i)=>{l.rotation.z=walking?Math.max(0,.34*Math.sin(gait+(i?Math.PI:0))):Math.max(0,.12*Math.sin(shovelStroke+(i?Math.PI:0)));});
    this.workerFallback.position.y=.22+(walking?.018*Math.abs(Math.sin(gait*2)):.012*Math.sin(shovelStroke*2));
    this.workerFallback.rotation.x=walking?.018*Math.sin(gait):.035*Math.sin(shovelStroke);
    this.workerFallback.rotation.z=walking?.018*Math.sin(gait):.025*Math.sin(shovelStroke);
    }
    if(this.riggedMotion){this.updateRiggedBody(motion,dt);this.updateRiggedFeet(motion,dt);this.poseRiggedHands(t,walking,dt,motion.clearing);}
    else this.syncFallbackShovel();
    this.updateShovelingSnow(motion,t,dt);
    this.playSlip(motion,t);
    if(this.riggedMotion)this.updateWinterBreath(t,motion);
    this.updateFootprints(t);
    this.snowTracks.upload(t);
    // The moon is stationary; cache its map between moving-caster updates.
    if(this.staticPoseDirty || this.nextMoonShadow===undefined || t>=this.nextMoonShadow){
      this.moonKey.shadow.needsUpdate=true;
      this.nextMoonShadow=t+1/(this.tracking?20:15);
    }
    this.composer.render(dt);this.hasRendered=true;this.staticPoseDirty=false;if(!this.motionPaused)this.requestRender();
  };
  dispose() { this.disposed=true;this.cancelAlps?.();cancelAnimationFrame(this.frame);this.detachGuestInput();this.resizeObserver.disconnect();this.host.removeEventListener('pointermove',this.onPointerMove);this.host.removeEventListener('pointerleave',this.onPointerLeave);document.removeEventListener('visibilitychange',this.onVisibility);this.pixelRatioMedia?.removeEventListener('change',this.watchPixelRatio);this.composer?.dispose();this.outputPass?.dispose();this.bloomPass?.dispose();this.environmentTarget?.dispose();this.skyUniforms?.noiseMap.value.dispose();this.footprintHeightTexture?.dispose();this.snowTracks.texture.dispose();this.spindrift?.material.uniforms.mist.value.dispose();this.weatherGround?.texture.dispose();this.snowMicroTexture?.dispose();this.treeLamps?.dispose();this.forestBarkTexture?.dispose();this.forestNeedleTexture?.dispose();this.timberEndTexture?.dispose();this.cabinGarlandMap?.dispose();if(this.workerSurfaces)for(const texture of Object.values(this.workerSurfaces))texture.dispose();this.surfaceTextures?.forEach(texture=>texture.dispose());this.renderer.domElement.removeEventListener('webglcontextlost',this.onContextLost);this.renderer.domElement.removeEventListener('webglcontextrestored',this.onContextRestored);for(const guest of [...this.guests,...this.animals,this.runner])guest.mesh.skeleton.dispose();this.renderer.dispose();this.scene.traverse(o=>{if(o.geometry)o.geometry.dispose(); if(o.material){const ms=Array.isArray(o.material)?o.material:[o.material];ms.forEach(m=>{if(m.map)m.map.dispose();m.dispose();});}});this.renderer.domElement.remove(); }
}

// Short mono pressure, whistle and crackle samples are synthesized once per
// AudioContext. Overlapping shells share the same distant stereo reflections.
const fireworkBuses = new WeakMap();

function fireworkSample(context, kind, variant) {
  const rate = 24000;
  const seconds = kind === 'lift' ? 1 : kind === 'crackle' ? 1.22 : 2.2;
  const buffer = context.createBuffer(1, Math.ceil(seconds * rate), rate);
  const data = buffer.getChannelData(0);
  let seed = 0x64deb31 + variant * 2530543;
  const random = () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed / 4294967296;
  };
  const tau = Math.PI * 2;
  if (kind === 'crackle') {
    // Irregular groups of tiny ruptures, each with a sharp front and air tail.
    for (let group = 0; group < 7; group++) {
      const onset = .12 * group + .09 * random();
      const count = 3 + Math.floor(random() * 6);
      for (let j = 0; j < count; j++) {
        const start = Math.floor((onset + .15 * random()) * rate);
        const volume = (.07 + .33 * random() ** 2) * (1 - .48 * onset);
        const decay = .0014 + .006 * random();
        let air = 0;
        for (let i = 0; i < 900; i++) {
          air += .63 * (random() * 2 - 1 - air);
          data[start + i] += volume * air * Math.exp(-i / (rate * decay));
        }
      }
    }
    return buffer;
  }
  let air = 0, mid = 0, low = 0, deep = 0, slow = 0, phase = 0, flutter = 0;
  for (let i = 0; i < data.length; i++) {
    const t = i / rate, noise = random() * 2 - 1;
    air += .69 * (noise - air);
    mid += .25 * (noise - mid);
    low += .061 * (noise - low);
    deep += .023 * (noise - deep);
    slow += .008 * (noise - slow);
    const body = low - slow, rumble = deep - slow;
    if (kind === 'lift') {
      // Launch thud, rough exhaust, and a receding, slightly unstable whistle.
      flutter += .002 * (noise - flutter);
      phase += tau / rate * ((960 + 195 * variant) * (1 - .54 * t)
        + 330 * Math.exp(-11 * t) + 230 * flutter + 9 * Math.sin(37 * t));
      const wind = smoothstep(0,.075,t) * (1 - smoothstep(.34,.99,t));
      const whistle = (.045 + variant * .011) * (1 + flutter * 5) *
        (Math.sin(phase) + .17 * Math.sin(phase * 2.01));
      data[i] = (body * 2.2 + mid * .45) * Math.exp(-28 * t)
        + wind * (.25 * (air - mid) + .38 * (mid - low) + whistle * smoothstep(.09,.28,t));
    } else {
      // The brief pressure front travels ahead of the rolling low-frequency tail.
      const wave = t * (730 + variant * 55);
      const pressure = (1 - wave) * Math.exp(-wave);
      const roll = .73 + .17 * Math.sin(t * 19 + variant) + .1 * Math.sin(t * 41);
      const crack = (air - low) * (.86 * Math.exp(-109 * t) + .22 * Math.exp(-21 * t));
      const thump = body * 3.55 * Math.exp(-10.2 * t) + (mid - low) * .68 * Math.exp(-17 * t);
      const thunder = rumble * 4.3 * roll * Math.exp(-2.68 * t);
      data[i] = Math.tanh(pressure + crack + thump + thunder) * (1 - smoothstep(1.8,2.2,t));
    }
  }
  return buffer;
}

function fireworkBus(context) {
  let bus = fireworkBuses.get(context);
  if (bus) return bus;
  const mix = context.createGain();
  const limiter = context.createDynamicsCompressor();
  limiter.threshold.value = -12;
  limiter.knee.value = 8;
  limiter.ratio.value = 5;
  limiter.attack.value = .002;
  limiter.release.value = .21;
  mix.connect(limiter);
  limiter.connect(context.destination);
  // Three separate, increasingly muffled reflections. No feedback loop.
  for (const [seconds, level, hz, pan] of [[.083,.24,2000,-.69],[.176,.18,970,.8],[.368,.13,425,-.2]]) {
    const delay = context.createDelay(.5), lowpass = context.createBiquadFilter();
    const volume = context.createGain(), wall = context.createStereoPanner();
    delay.delayTime.value = seconds;
    lowpass.type = 'lowpass';
    lowpass.frequency.value = hz;
    lowpass.Q.value = .45;
    volume.gain.value = level;
    wall.pan.value = pan;
    mix.connect(delay).connect(lowpass).connect(volume).connect(wall).connect(limiter);
  }
  bus = {mix, buffers: new Map()};
  fireworkBuses.set(context, bus);
  return bus;
}

function playFireworkCue(context, type, shell) {
  const {mix, buffers} = fireworkBus(context);
  const voice = (kind, delay, speed, volume, pan) => {
    const variant = shell.variant, key = kind + variant;
    if (!buffers.has(key)) buffers.set(key, fireworkSample(context, kind, variant));
    const source = context.createBufferSource();
    const level = context.createGain(), spatial = context.createStereoPanner();
    source.buffer = buffers.get(key);
    source.playbackRate.value = speed;
    level.gain.value = volume * shell.gain;
    spatial.pan.value = clamp(pan, -.92, .92);
    source.connect(level).connect(spatial).connect(mix);
    source.onended = () => {source.disconnect();level.disconnect();spatial.disconnect();};
    source.start(context.currentTime + delay);
  };
  if (type === 'lift') {
    voice('lift', .012, 1 / shell.ascent, .58, shell.pan * .64);
    return;
  }
  // The sound arrives slightly after the flash, according to the burst's range.
  const lag = clamp(shell.range / 343, .055, .19);
  voice('burst', lag, shell.pitch, .88, shell.pan);
  const cascade = shell.shape === 'willow', split = shell.shape === 'crown';
  voice('crackle', lag + shell.crackle,
    shell.pitch * (cascade ? .84 : 1.08), split || cascade ? .78 : .4, shell.pan * .74);
}

function storedPreference(key,fallback) {
  try{const value=localStorage.getItem(key);return value===null?fallback:JSON.parse(value);}catch{return fallback;}
}
function savePreference(key,value) {try{localStorage.setItem(key,JSON.stringify(value));}catch{}}
function trackTitle(track) {
  let value=String(track?.name||track?.url?.split('/').pop()||'Музыка не найдена');try{value=decodeURIComponent(value);}catch{}
  return value.replace(/\.(mp3|ogg|wav|m4a|aac|flac|opus)$/i,'').replace(/_/g,' ');
}
function formatMediaTime(seconds) {if(!Number.isFinite(seconds)||seconds<0)return '—:—';const value=Math.floor(seconds);return Math.floor(value/60)+':'+String(value%60).padStart(2,'0');}
class WinterPlaylist {
  constructor(count,current=0,shuffled=true,random=Math.random) {this.count=count;this.current=count?clamp(current,0,count-1):0;this.shuffled=shuffled;this.random=random;this.bag=[];this.history=[this.current];this.cursor=0;this.initialBag=true;}
  setShuffled(value) {this.shuffled=value;this.bag=[];this.initialBag=true;}
  nextRandom() {
    if(!this.bag.length){this.bag=Array.from({length:this.count},(_,i)=>i).filter(i=>!this.initialBag||i!==this.current);this.initialBag=false;for(let i=this.bag.length-1;i>0;i--){const j=Math.floor(this.random()*(i+1));[this.bag[i],this.bag[j]]=[this.bag[j],this.bag[i]];}if(this.bag[this.bag.length-1]===this.current&&this.bag.length>1)[this.bag[0],this.bag[this.bag.length-1]]=[this.bag[this.bag.length-1],this.bag[0]];}
    return this.bag.pop()??this.current;
  }
  move(direction) {
    if(this.count<2)return this.current;
    if(direction<0&&this.cursor>0)return this.current=this.history[--this.cursor];
    if(direction>0&&this.cursor<this.history.length-1)return this.current=this.history[++this.cursor];
    const next=this.shuffled?this.nextRandom():(this.current+direction+this.count)%this.count;
    if(direction<0){this.history.unshift(next);this.cursor=0;}else{this.history.push(next);this.cursor++;}
    if(this.history.length>Math.max(100,this.count*3)){if(direction<0)this.history.pop();else{this.history.shift();this.cursor=Math.max(0,this.cursor-1);}}
    return this.current=next;
  }
}
const winterIcons={
  play:'M8 5v14l11-7z',pause:'M8 5v14M16 5v14',previous:'M5 5v14M19 5 8 12l11 7z',next:'M19 5v14M5 5l11 7-11 7z',
  shuffle:'M3 6h3c4 0 8 12 12 12h3M18 15l3 3-3 3M3 18h3c2 0 4-3 5-6M14 8c1-1 3-2 4-2h3M18 3l3 3-3 3',
  sound:'M3 9v6h4l5 4V5L7 9H3M16 8c3 2 3 6 0 8M19 5c5 4 5 10 0 14',mute:'M3 9v6h4l5 4V5L7 9H3M16 9l6 6M22 9l-6 6'
};
function WinterIcon({name}) {return h('svg',{viewBox:'0 0 24 24',width:20,height:20,fill:name==='play'?'currentColor':'none',stroke:'currentColor',strokeWidth:1.7,strokeLinecap:'round',strokeLinejoin:'round','aria-hidden':'true',focusable:'false'},h('path',{d:winterIcons[name]}));}

function Scene({following,onGuest,onReady,onError,onState,garlandMode,motionPaused,onFireworkCue,onFireworkActivity}) {
  const ref=useRef(null),sceneRef=useRef(null),[loading,setLoading]=useState(true);
  useEffect(()=>{
    let scene,active=true,timer;onError('');onState('loading');onFireworkActivity(false);setLoading(true);
    try{
      scene=new WinterScene(ref.current,{onGuest,motionPaused,onFireworkCue,onFireworkActivity,onContextLost:()=>{if(active){onState('error');onError('Изображение прервалось. Можно восстановить зимнюю сцену.');}},onContextRestored:()=>{if(active){onError('');onState('ready');}}});
      sceneRef.current=scene;scene.setGarlandMode(garlandMode);onReady(()=>()=>scene.launch());
      const finish=partial=>{if(!active)return;setLoading(false);if(!scene.contextLost)onState(partial?'partial':'ready');};
      timer=setTimeout(()=>finish(false),8000);
      Promise.all([...(scene.surfaceTasks||[]),scene.workerTask]).then(results=>{clearTimeout(timer);finish(results.some(result=>result===false));scene.requestRender();});
    }catch(error){console.error(error);setLoading(false);onState('error');onError('Не удалось открыть зимнюю сцену. Попробуйте загрузить её ещё раз.');}
    return()=>{active=false;clearTimeout(timer);sceneRef.current=null;scene?.dispose();};
  },[]);
  useEffect(()=>{sceneRef.current?.setGarlandMode(garlandMode);},[garlandMode]);
  useEffect(()=>{sceneRef.current?.followWorker(following);},[following]);
  useEffect(()=>{sceneRef.current?.setMotionPaused(motionPaused);},[motionPaused]);
  return h(React.Fragment,null,h('div',{className:'scene-host',ref,'aria-busy':loading}),loading&&h('div',{className:'scene-loading',role:'status'},h('span',{className:'loading-mark','aria-hidden':'true'},'✦'),h('span',null,'Готовим зимний вечер…')));
}

const MusicPlayer=React.memo(function MusicPlayer({tracks}) {
  const audioRef=useRef(null),queueRef=useRef(null),needsGesture=useRef(false),attemptRef=useRef(null);
  const [shuffled,setShuffled]=useState(()=>storedPreference('nytree:shuffle',true)!==false);
  if(!queueRef.current)queueRef.current=new WinterPlaylist(tracks.length,Number(boot.firstIndex)||0,shuffled);
  const [index,setIndex]=useState(queueRef.current.current),[playing,setPlaying]=useState(false),[muted,setMuted]=useState(()=>storedPreference('nytree:muted',false)===true),[volume,setVolume]=useState(()=>{const saved=Number(storedPreference('nytree:volume',.55));return Number.isFinite(saved)?clamp(saved,0,1):.55;}),[status,setStatus]=useState(''),[duration,setDuration]=useState(0),[position,setPosition]=useState(0);
  const track=tracks[index],title=trackTitle(track),available=!!track,canSeek=Number.isFinite(duration)&&duration>0;
  useEffect(()=>{
    const audio=audioRef.current;if(!audio||!track)return;let active=true;
    setStatus('loading');setPosition(0);setDuration(0);audio.src=track.url;audio.load();
    const attempt=()=>audio.play().then(()=>{if(active){needsGesture.current=false;setStatus('');}}).catch(error=>{if(!active||error.name==='AbortError')return;setPlaying(false);needsGesture.current=error.name==='NotAllowedError';setStatus(needsGesture.current?'blocked':'error');});attemptRef.current=attempt;attempt();
    const unlock=event=>{if(event.type==='keydown'&&!['Enter',' '].includes(event.key))return;if(needsGesture.current&&!event.target?.closest?.('.player'))attempt();};
    window.addEventListener('pointerdown',unlock,{passive:true});window.addEventListener('keydown',unlock);
    return()=>{active=false;attemptRef.current=null;window.removeEventListener('pointerdown',unlock);window.removeEventListener('keydown',unlock);};
  },[index,track?.url]);
  useEffect(()=>{const audio=audioRef.current;if(audio){audio.volume=volume;audio.muted=muted;}savePreference('nytree:volume',volume);savePreference('nytree:muted',muted);},[volume,muted]);
  const move=direction=>{if(!available)return;const next=queueRef.current.move(direction);if(next===index){audioRef.current.currentTime=0;attemptRef.current?.();}else setIndex(next);};
  const togglePlay=()=>{const audio=audioRef.current;if(!audio||!available)return;if(audio.paused)attemptRef.current?.();else{needsGesture.current=false;audio.pause();}};
  const toggleShuffle=()=>{const next=!shuffled;queueRef.current.setShuffled(next);setShuffled(next);savePreference('nytree:shuffle',next);};
  const metadata=event=>{const value=event.currentTarget.duration;setDuration(Number.isFinite(value)&&value>0?value:0);};
  const statusText=!available?'Добавьте композиции в папку music':status==='blocked'?'Нажмите ▶, чтобы включить музыку':status==='error'?'Трек не открылся. Выберите следующий':status==='loading'?'Загружаем композицию…':(shuffled?'Вперемешку':'По порядку')+' · '+tracks.length+' композиций';
  const control=(name,label,onClick,extra={})=>h('button',{type:'button',className:'icon-button',onClick,'aria-label':label,title:label,disabled:!available,...extra},h(WinterIcon,{name}));
  return h('footer',{className:'player glass','aria-label':'Музыкальный плеер'},
    h('div',{className:'track-info'},h('div',{className:'eyebrow'},'♫ Зимнее радио'),h('strong',{id:'now-playing',title},title),h('small',{className:status?'status':'',role:'status','aria-live':'polite'},statusText)),
    h('div',{className:'player-controls',role:'group','aria-label':'Управление музыкой'},control('previous','Предыдущая композиция',()=>move(-1)),control(playing?'pause':'play',playing?'Приостановить музыку':'Включить музыку',togglePlay,{className:'play-button'}),control('next','Следующая композиция',()=>move(1)),control('shuffle','Случайный порядок',toggleShuffle,{'aria-pressed':shuffled,className:'icon-button shuffle'}),control(muted?'mute':'sound',muted?'Включить звук музыки':'Выключить звук музыки',()=>setMuted(v=>!v),{'aria-pressed':muted}),
      h('label',{className:'volume'},h('span',null,'Громкость'),h('input',{type:'range',min:0,max:1,step:.01,value:volume,disabled:!available,onChange:event=>setVolume(Number(event.target.value)),'aria-label':'Громкость музыки','aria-valuetext':Math.round(volume*100)+'%'}))),
    h('div',{className:'timeline'},h('time',null,formatMediaTime(position)),h('input',{type:'range',min:0,max:canSeek?duration:1,step:.1,value:canSeek?clamp(position,0,duration):0,disabled:!canSeek,'aria-label':'Позиция в композиции','aria-valuetext':canSeek?formatMediaTime(position)+' из '+formatMediaTime(duration):'Длительность пока неизвестна',onChange:event=>{if(!canSeek)return;const next=clamp(Number(event.target.value),0,duration);audioRef.current.currentTime=next;setPosition(next);}}),h('time',null,formatMediaTime(canSeek?duration:NaN))),
    h('audio',{ref:audioRef,preload:'metadata',autoPlay:true,playsInline:true,onPlay:()=>{setPlaying(true);setStatus('');needsGesture.current=false;},onPause:()=>setPlaying(false),onEnded:()=>move(1),onLoadedMetadata:metadata,onDurationChange:metadata,onTimeUpdate:event=>setPosition(Math.max(0,event.currentTarget.currentTime||0)),onError:()=>{setPlaying(false);setStatus('error');needsGesture.current=false;}}));
});

function App() {
  const tracks=Array.isArray(boot.tracks)?boot.tracks:[],[sceneError,setSceneError]=useState(''),[sceneState,setSceneState]=useState('loading'),[sceneVersion,setSceneVersion]=useState(0),[fire,setFire]=useState(()=>()=>[]),[time,setTime]=useState(Date.now()),audioContext=useRef(null),[fireworkActive,setFireworkActive]=useState(false),[garlandMode,setGarlandMode]=useState(0),[motionPaused,setMotionPaused]=useState(()=>window.matchMedia?.('(prefers-reduced-motion: reduce)').matches||false);
  const localDate=new Date(time),year=localDate.getFullYear(),newYear=year+1;
  const celebrating=localDate.getMonth()===0&&localDate.getDate()===1;
  const minutesToday=localDate.getHours()*60+localDate.getMinutes();
  const nextYear=useMemo(()=>new Date(newYear,0,1),[newYear]);
  const ready=sceneState==='ready'||sceneState==='partial';
  const [following,setFollowing]=useState(false);
  useEffect(()=>{
    const escape=e=>{
      if(e.key==='Escape')setFollowing(false);
      if(!ready||fireworkActive||e.ctrlKey||e.altKey||e.metaKey||e.repeat||following)return;
      if(e.target?.closest?.('input,select,textarea,[contenteditable]'))return;
      if(['1','2','3',String(TREE_VIEW),'5','6'].includes(e.key))setFollowing(Number(e.key));
    };
    document.addEventListener('keydown',escape);
    return ()=>document.removeEventListener('keydown',escape);
  },[following,ready,fireworkActive]);
  useEffect(()=>{if(fireworkActive)setFollowing(false);},[fireworkActive]);
  const pendingMidnight=useRef(null),launchedMidnight=useRef(null);
  useEffect(()=>{const id=setInterval(()=>setTime(Date.now()),1000);return()=>clearInterval(id);},[]);
  useEffect(()=>()=>{audioContext.current?.close().catch(()=>{});},[]);
  useEffect(()=>{
    const syncSound = () => {
      const context = audioContext.current;
      if (!context || context.state === 'closed') return;
      if (motionPaused || document.hidden) context.suspend().catch(()=>{});
      else if (fireworkActive) context.resume().catch(()=>{});
    };
    syncSound();
    document.addEventListener('visibilitychange',syncSound);
    return ()=>document.removeEventListener('visibilitychange',syncSound);
  },[motionPaused,fireworkActive]);
  useEffect(()=>{const media=window.matchMedia?.('(prefers-reduced-motion: reduce)');if(!media)return;const change=event=>setMotionPaused(event.matches);media.addEventListener?.('change',change);return()=>media.removeEventListener?.('change',change);},[]);
  useEffect(()=>{
    if(!celebrating||motionPaused||minutesToday>=5){pendingMidnight.current=null;return;}
    if(minutesToday===0&&launchedMidnight.current!==year)pendingMidnight.current=year;
    if(pendingMidnight.current!==year||!ready||fireworkActive||document.hidden)return;
    if(fire().length){launchedMidnight.current=year;pendingMidnight.current=null;}
  },[time,year,celebrating,minutesToday,ready,motionPaused,fireworkActive,fire]);
  const playCue = (type, shell) => {
    const context = audioContext.current;
    if (context?.state === 'running') playFireworkCue(context, type, shell);
  };
  const burst = () => {
    try {
      const Audio = window.AudioContext || window.webkitAudioContext;
      if (Audio) {
        const context = audioContext.current ||= new Audio();
        if (context.state !== 'running') context.resume().catch(() => {});
      }
    } catch {}
    fire();
  };
  const remaining=Math.max(0,nextYear.getTime()-time);
  const unit=(value,one,few,many)=>{
    const n=Number(value);
    return n%100>=11&&n%100<=14?many:n%10===1?one:n%10>=2&&n%10<=4?few:many;
  };
  const values=[[Math.floor(remaining/86400000),'дней'],[String(Math.floor(remaining/3600000)%24).padStart(2,'0'),'часов'],[String(Math.floor(remaining/60000)%60).padStart(2,'0'),'минут'],[String(Math.floor(remaining/1000)%60).padStart(2,'0'),'секунд']];
  const labels = [['день','дня','дней'],['час','часа','часов'],['минута','минуты','минут'],['секунда','секунды','секунд']];
  return h('main',{className:'app-shell'},h('section',{className:'stage','aria-label':'Зимняя новогодняя сцена'},h(Scene,{following,onGuest:setFollowing,key:sceneVersion,onReady:setFire,onError:setSceneError,onState:setSceneState,garlandMode,motionPaused,onFireworkCue:playCue,onFireworkActivity:setFireworkActive}),
    h('header',{className:'topline'},h('h1',null,'✦ Зимняя сказка')),
    h('section',{className:'countdown glass',style:{transition:'opacity .5s',opacity:(fireworkActive||typeof following==='number')&&!celebrating?0:1,pointerEvents:fireworkActive||typeof following==='number'?'none':undefined},'aria-labelledby':'countdown-heading'},h('h2',{id:'countdown-heading',className:'eyebrow'},celebrating?'ПРАЗДНИК НАСТУПИЛ':'ДО НОВОГО ГОДА'),celebrating?h('div',{className:'celebration',role:'status'},'С Новым Годом!'):h('div',{className:'digits'},values.map(([value,label],i)=>h('div',{key:label},h('b',null,value),h('small',null,unit(value,...labels[i]))))),h('div',{className:'year-label'},celebrating?'Пусть год будет волшебным':'1 января '+newYear)),
    h('button',{type:'button',className:'keeper-view glass-button',disabled:!ready,
      'aria-pressed':!!following,'aria-label':following?'Вернуться к общему плану':'Камера за дворником',
      title:following?'Общий план (Esc)':'Камера за дворником',onClick:()=>setFollowing(value=>!value)},
      h('svg',{viewBox:'0 0 24 24',fill:'none',stroke:'currentColor',strokeWidth:1.75,strokeLinejoin:'round','aria-hidden':true},
        h('path',{d:'M3 6.5h4L9 4h6l2 2.5h4a1 1 0 0 1 1 1V19a1 1 0 0 1-1 1H3a1 1 0 0 1-1-1V7.5a1 1 0 0 1 1-1Z'}),
        h('circle',{cx:12,cy:13,r:4})),
      h('span',null,following?'Общий план':'За дворником')),
    h('div',{className:'scene-actions',role:'group','aria-label':'Управление сценой'},h('button',{type:'button',className:'glass-button',onClick:()=>setGarlandMode(mode=>(mode+1)%4),disabled:!ready,title:'Сменить режим гирлянды'},'Гирлянда: '+['переливы','тёплая','радуга','выкл.'][garlandMode]),h('button',{type:'button',className:'glass-button fire-button',onClick:burst,disabled:!ready||motionPaused||fireworkActive,'aria-busy':fireworkActive,title:fireworkActive?'Салют в небе':motionPaused?'Возобновите сцену, чтобы запустить салют':'Запустить праздничный салют'},fireworkActive?'✦ Салют в небе':'✦ Запустить салют'),h('button',{type:'button',className:'motion-button',onClick:()=>setMotionPaused(value=>!value),'aria-pressed':motionPaused,'aria-label':motionPaused?'Оживить сцену':'Пауза сцены',title:motionPaused?'Оживить сцену':'Пауза сцены'},h('span',{className:'motion-symbol','aria-hidden':'true'},motionPaused?'▶':'Ⅱ'),h('span',{className:'motion-label'},motionPaused?'Оживить сцену':'Пауза сцены'))),
    sceneState==='partial'&&h('div',{className:'asset-notice',role:'status'},'Некоторые детали не загрузились. ',h('button',{type:'button',onClick:()=>setSceneVersion(value=>value+1)},'Повторить')),
    sceneError&&h('div',{className:'error-toast',role:'alert'},h('p',null,sceneError),h('button',{type:'button',className:'glass-button',onClick:()=>setSceneVersion(value=>value+1)},'Восстановить сцену'))),h(MusicPlayer,{tracks}));
}
createRoot(document.getElementById('root')).render(h(App));
