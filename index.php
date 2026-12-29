<?php
header('Cache-Control: no-cache, must-revalidate');
$musicRoot = __DIR__ . DIRECTORY_SEPARATOR . 'music';
$extensions = ['mp3', 'ogg', 'wav', 'm4a', 'aac', 'flac', 'opus'];
$tracks = [];
if (is_dir($musicRoot)) {
    $iterator = new RecursiveIteratorIterator(new RecursiveDirectoryIterator($musicRoot, FilesystemIterator::SKIP_DOTS));
    foreach ($iterator as $file) {
        if (!$file->isFile() || !in_array(strtolower($file->getExtension()), $extensions, true)) continue;
        $relative = substr($file->getPathname(), strlen($musicRoot) + 1);
        $url = implode('/', array_map('rawurlencode', explode(DIRECTORY_SEPARATOR, $relative)));
        $tracks[] = ['url' => 'music/' . $url, 'name' => $file->getBasename()];
    }
}
usort($tracks, static fn($a, $b) => strnatcasecmp($a['name'], $b['name']));
$firstIndex = count($tracks) ? random_int(0, count($tracks) - 1) : 0;
$boot = json_encode(['tracks' => $tracks, 'firstIndex' => $firstIndex], JSON_HEX_TAG | JSON_HEX_AMP | JSON_HEX_APOS | JSON_HEX_QUOT | JSON_UNESCAPED_UNICODE | JSON_UNESCAPED_SLASHES);
?>
<!doctype html>
<html lang="ru">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
  <meta name="theme-color" content="#03111b">
  <meta name="description" content="Объёмная новогодняя деревня: ёлка, северное сияние, метель и праздничная музыка.">
  <title>Зимняя сказка — новогодняя ночь</title>
  <link rel="icon" type="image/svg+xml" href="data:image/svg+xml,%3Csvg%20xmlns%3D%22http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg%22%20viewBox%3D%220%200%2064%2064%22%3E%3Crect%20width%3D%2264%22%20height%3D%2264%22%20rx%3D%2214%22%20fill%3D%22%2303111b%22%2F%3E%3Cpath%20d%3D%22M32%206%2039%2024%2059%2025%2043%2038%2048%2058%2032%2047%2016%2058%2021%2038%205%2025%2025%2024Z%22%20fill%3D%22%23f5d27e%22%2F%3E%3C%2Fsvg%3E">
  <link rel="stylesheet" href="assets/css/react-three.css?v=<?= (int) filemtime(__DIR__ . '/assets/css/react-three.css') ?>">
  <link rel="preload" as="fetch" crossorigin="anonymous" href="assets/models/winter-worker/WinterKeeper.glb?v=301b842f5744">
  <script type="importmap">
    {"imports":{"react":"./assets/vendor/react-19.3.1/react.mjs","react-dom/client":"./assets/vendor/react-dom-19.3.1/client.mjs","three":"./assets/vendor/three-0.187.0/three.mjs","three/addons/":"./assets/vendor/three-0.187.0/addons/"}}
  </script>
  <link rel="modulepreload" href="assets/js/react-three.js?v=<?= (int) filemtime(__DIR__ . '/assets/js/react-three.js') ?>">
  <link rel="modulepreload" href="assets/vendor/three-0.187.0/three.mjs">
  <link rel="modulepreload" href="assets/vendor/three-0.187.0/build/three.core.mjs">
  <link rel="modulepreload" href="assets/vendor/three-0.187.0/addons/lights/RectAreaLightTexturesLib.js">
</head>
<body>
  <div id="root"><section id="winter-startup" class="startup-screen" role="status" aria-live="polite"><span class="startup-star" aria-hidden="true">✦</span><h1>Зимняя сказка</h1><p id="winter-startup-message">Готовим зимний вечер…</p><button id="winter-startup-retry" type="button" class="glass-button" aria-label="Повторить загрузку" hidden>Повторить загрузку</button><noscript>Для зимней 3D-сцены включите JavaScript.</noscript></section></div>
  <script id="winter-boot" type="application/json"><?= $boot ?: '{"tracks":[],"firstIndex":0}' ?></script>
  <script>
  (() => {
    const root = document.getElementById('root');
    const status = document.getElementById('winter-startup');
    const message = document.getElementById('winter-startup-message');
    const retry = document.getElementById('winter-startup-retry');
    const fail = () => {
      if (!root.contains(status)) return;
      message.textContent = 'Не удалось загрузить зимнюю сцену. Проверьте подключение и повторите попытку.';
      retry.hidden = false;
    };
    const onError = event => { if (event.target instanceof HTMLScriptElement && event.target.type === 'module') fail(); };
    const timer = setTimeout(fail, 20000);
    const observer = new MutationObserver(() => {
      if (root.contains(status)) return;
      clearTimeout(timer);
      window.removeEventListener('error', onError, true);
      observer.disconnect();
    });
    observer.observe(root, { childList: true });
    window.addEventListener('error', onError, true);
    retry.addEventListener('click', () => window.location.reload());
  })();
  </script>
  <script type="module" src="assets/js/react-three.js?v=<?= (int) filemtime(__DIR__ . '/assets/js/react-three.js') ?>"></script>
</body>
</html>
