/* Two satellites pass over this page.
   An optical one images a strip of ground in colour; a radar one comes back over the
   same strip and images it in grey. The pixels that changed between the two passes
   stay lit for a while.

   Decoration only. On a wide screen it is drawn in the empty margins beside the text;
   on a narrow one, in a thin band under the navigation bar. It never covers the text,
   does not run where the reader asked for less motion, and "Pause" in the footer stops it. */
(function () {
  'use strict';

  var CELL  = 7;        /* size of one image pixel on screen (CSS px) */
  var PAD   = 32;       /* room on both sides of the strip for the satellite itself */
  var SPEED = 70;       /* how fast a satellite travels (CSS px per second) */
  var TRAIL = 3.8;      /* how long an imaged row stays visible behind it (s) */
  var HOLD  = 7.0;      /* how long a changed pixel stays lit (s) */
  var EDGE  = 70;       /* satellites start and end this far outside the visible track */

  var INK = '58,93,122';                 /* the site's accent */
  var OPTICAL = { water: [72, 132, 150, 0.50], veg: [118, 142, 78, 0.50], bare: [198, 176, 128, 0.48], built: [150, 108, 128, 0.54] };
  var RADAR   = { water: 0.05, veg: 0.19, bare: 0.12, built: 0.44 };   /* how strongly each surface answers the radar */
  var CHANGE  = '196,98,24';

  var motion = window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)') : { matches: false };
  var note = null, button = null;         /* the line about the satellites in the footer, and its Pause button */
  var manual = !!window.__passesManual;   /* tests drive the clock themselves */
  var paused = false;
  try { paused = window.localStorage.getItem('passes') === 'off'; } catch (e) {}

  var lanes = [];
  var raf = 0, last = 0, origin = 0, stoppedAt = 0;

  /* ---------- ground: every pass over a strip gets its own piece of it */
  function hash(ix, iy, seed) {
    var h = Math.imul(ix, 374761393) ^ Math.imul(iy, 668265263) ^ Math.imul(seed, 1442695041);
    h = Math.imul(h ^ (h >>> 13), 1274126177);
    return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
  }
  function smooth(x, y, seed) {            /* neighbouring pixels belong to the same field, lake or town */
    var x0 = Math.floor(x), y0 = Math.floor(y), fx = x - x0, fy = y - y0;
    fx = fx * fx * (3 - 2 * fx); fy = fy * fy * (3 - 2 * fy);
    var a = hash(x0, y0, seed), b = hash(x0 + 1, y0, seed), c = hash(x0, y0 + 1, seed), d = hash(x0 + 1, y0 + 1, seed);
    return a + (b - a) * fx + (c - a) * fy + (a - b - c + d) * fx * fy;
  }
  function ground(rows, cols, seed) {
    var kind = new Array(rows * cols), tone = new Float32Array(rows * cols), grain = new Float32Array(rows * cols), changed = new Uint8Array(rows * cols);
    var r, c, i;
    for (r = 0; r < rows; r++) {
      for (c = 0; c < cols; c++) {
        i = r * cols + c;
        var land = smooth(r * 0.06, c * 0.13, seed), town = smooth(r * 0.10 + 31, c * 0.17 + 7, seed + 5);
        if (land < 0.31) kind[i] = 'water';
        else if (town > 0.54) kind[i] = ((r + seed) % 3 !== 2 && (c + seed) % 3 !== 2) ? 'built' : 'bare';   /* blocks of buildings, streets between them */
        else kind[i] = land < 0.70 ? 'veg' : 'bare';
        tone[i]  = 0.84 + 0.32 * hash(r, c, seed + 11);
        grain[i] = 0.50 + 1.00 * hash(r, c, seed + 23);      /* radar speckle */
      }
    }
    /* a handful of small places where something changed between the two passes */
    var want = Math.max(2, Math.round(rows * cols / 480)), tries = 0, placed = 0;
    while (placed < want && tries++ < 500) {
      r = 2 + Math.floor(hash(tries, 1, seed + 41) * (rows - 5));
      c = Math.floor(hash(tries, 2, seed + 43) * (cols - 1));
      if (r < 0 || kind[r * cols + c] === 'water') continue;
      var tall = hash(tries, 3, seed + 47) > 0.5 ? 3 : 2, ok = true, dr, dc;
      for (dr = -3; dr < tall + 3 && ok; dr++) for (dc = -3; dc < 5; dc++) {
        var rr = r + dr, cc = c + dc;
        if (rr >= 0 && rr < rows && cc >= 0 && cc < cols && changed[rr * cols + cc]) { ok = false; break; }
      }
      if (!ok || r + tall > rows) continue;
      for (dr = 0; dr < tall; dr++) for (dc = 0; dc < 2; dc++) changed[(r + dr) * cols + c + dc] = 1;
      placed++;
    }
    return { kind: kind, tone: tone, grain: grain, changed: changed };
  }

  /* ---------- where to draw */
  function lane(canvas, wid, len, cols, pad, across, n, scale, tags) {
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var w = across ? len : wid, h = across ? wid : len;      /* a band lies on its side */
    canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr);
    canvas.style.width = w + 'px'; canvas.style.height = h + 'px';
    canvas.setAttribute('aria-hidden', 'true');
    var pass = (len + 2 * EDGE) / SPEED;
    return {
      canvas: canvas, ctx: canvas.getContext('2d'), dpr: dpr, across: across,
      wid: wid, len: len, cols: cols, pad: pad, rows: Math.ceil(len / CELL) + 1, scale: scale, tags: tags,
      pass: pass,                                             /* seconds one satellite needs to cross */
      period: 2 * pass + 0.8 + 0.5 + HOLD + 1.6 + 2.5,        /* optical, radar, changes held, a breath */
      offset: n * (pass + 0.8),                               /* the second margin starts while the first is on its radar pass */
      index: -1, scene: null, seed: 7 + n * 101
    };
  }
  function build() {
    lanes.forEach(function (l) { l.canvas.remove(); });
    lanes = [];
    document.documentElement.classList.remove('has-pass-band');
    var frame = document.querySelector('.container');
    if (!frame || motion.matches) { controls(); return; }
    var box = frame.getBoundingClientRect(), vw = document.documentElement.clientWidth, vh = window.innerHeight;
    var margin = Math.min(box.left, vw - box.right);
    var cols = Math.min(16, Math.floor((margin - 2 * PAD - 16) / CELL));
    if (cols >= 11) {
      /* wide screen: one lane in each margin */
      var wid = cols * CELL + 2 * PAD, centre = Math.min(margin / 2, 230);
      ['right', 'left'].forEach(function (side, n) {
        var canvas = document.createElement('canvas');
        canvas.className = 'pass-lane';
        canvas.style.left = Math.round(side === 'right' ? box.right + centre - wid / 2 : box.left - centre - wid / 2) + 'px';
        document.body.appendChild(canvas);
        lanes.push(lane(canvas, wid, vh, cols, PAD, false, n, 1.2, true));
      });
    } else {
      /* narrow screen: one band across the top, under the navigation bar */
      var band = document.createElement('canvas');
      band.className = 'pass-band';
      frame.parentNode.insertBefore(band, frame);
      document.documentElement.classList.add('has-pass-band');
      lanes.push(lane(band, 5 * CELL + 22, vw, 5, 11, true, 0, 0.86, false));
    }
    controls();
  }

  /* ---------- drawing (in lane coordinates: x across the track, y along it) */
  function satellite(ctx, l, y, dir, radar, t) {
    var x = l.wid / 2, k = l.scale;
    /* the line it is imaging right now */
    ctx.strokeStyle = 'rgba(' + INK + ',0.40)'; ctx.lineWidth = 1;
    if (radar) ctx.setLineDash([3, 3]);
    ctx.beginPath(); ctx.moveTo(l.pad - 5, Math.round(y) + 0.5); ctx.lineTo(l.wid - l.pad + 5, Math.round(y) + 0.5); ctx.stroke();
    ctx.setLineDash([]);

    ctx.save();
    ctx.translate(x, y);
    ctx.scale(k, k);
    if (dir < 0) ctx.rotate(Math.PI);                         /* nose first, whichever way it flies */
    ctx.lineWidth = 1.2 / k * (k < 1 ? 1 : 1.1); ctx.lineJoin = 'round';
    ctx.strokeStyle = 'rgba(' + INK + ',0.92)'; ctx.fillStyle = '#fbfaf7';
    function box(bx, by, bw, bh) { ctx.beginPath(); ctx.rect(bx, by, bw, bh); ctx.fill(); ctx.stroke(); }
    if (!radar) {
      box(-22, -4.5, 15, 9); box(7, -4.5, 15, 9);             /* two solar wings */
      ctx.beginPath(); ctx.moveTo(-17, -4.5); ctx.lineTo(-17, 4.5); ctx.moveTo(-12, -4.5); ctx.lineTo(-12, 4.5);
      ctx.moveTo(12, -4.5); ctx.lineTo(12, 4.5); ctx.moveTo(17, -4.5); ctx.lineTo(17, 4.5); ctx.stroke();
      box(-5, -8, 10, 16);                                    /* body */
      ctx.beginPath(); ctx.arc(0, 8, 2.6, 0, Math.PI * 2); ctx.fill(); ctx.stroke();   /* telescope, looking ahead */
    } else {
      box(-3.5, -15, 7, 30);                                  /* long radar antenna */
      box(-19, -4, 13, 8);                                    /* one solar wing */
      ctx.beginPath(); ctx.moveTo(-14.5, -4); ctx.lineTo(-14.5, 4); ctx.moveTo(-10.5, -4); ctx.lineTo(-10.5, 4); ctx.stroke();
      for (var p = 0; p < 2; p++) {                           /* its own pulses: radar brings its light with it */
        var ph = ((t * 1.1 + p * 0.5) % 1), rad = 7 + ph * 13;
        ctx.strokeStyle = 'rgba(' + INK + ',' + (0.55 * (1 - ph)).toFixed(3) + ')';
        ctx.beginPath(); ctx.arc(4, 0, rad, -0.9, 0.9); ctx.stroke();
      }
    }
    ctx.restore();

    if (l.tags) {                                             /* a small name tag ahead of it */
      ctx.font = '500 12px "Homepage Sans", "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillStyle = 'rgba(100,107,118,0.95)';
      ctx.fillText(radar ? 'radar' : 'optical', x, y + dir * 36);
    }
  }

  function drawLane(l, time) {
    var ctx = l.ctx, t = time - l.offset, cols = l.cols, pad = l.pad;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.clearRect(0, 0, l.canvas.width, l.canvas.height);
    if (t < 0) return;
    if (l.across) ctx.setTransform(0, l.dpr, l.dpr, 0, 0, 0); else ctx.setTransform(l.dpr, 0, 0, l.dpr, 0, 0);
    var index = Math.floor(t / l.period); t -= index * l.period;
    if (index !== l.index) { l.index = index; l.scene = ground(l.rows, cols, l.seed + index * 13); }
    var s = l.scene, radarStart = l.pass + 0.8;
    var yOpt = -EDGE + SPEED * t;                             /* the optical satellite flies down (or across) the page */
    var yRad = l.len + EDGE - SPEED * (t - radarStart);       /* the radar one comes back the other way */
    var r, c, i, y, age, a, size = CELL - 1.6;

    for (r = 0; r < l.rows; r++) {
      y = r * CELL;
      var tOpt = (y + EDGE) / SPEED, tRad = radarStart + (l.len + EDGE - y) / SPEED;
      age = t - tOpt;                                         /* optical image, fading behind the satellite */
      if (age >= 0 && age < TRAIL) {
        a = Math.min(1, age / 0.2) * Math.pow(1 - age / TRAIL, 1.1);
        for (c = 0; c < cols; c++) {
          i = r * cols + c;
          var col = OPTICAL[s.kind[i]];
          ctx.fillStyle = 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + (col[3] * s.tone[i] * a).toFixed(3) + ')';
          ctx.fillRect(pad + c * CELL + 0.8, y + 0.8, size, size);
        }
      }
      age = t - tRad;                                         /* radar image, and what it found changed */
      if (age >= 0) {
        a = age < TRAIL ? Math.min(1, age / 0.2) * Math.pow(1 - age / TRAIL, 1.1) : 0;
        var lit = age - 0.5, glow = lit < 0 ? 0 : lit < 0.3 ? lit / 0.3 : lit < HOLD ? 1 : Math.max(0, 1 - (lit - HOLD) / 1.6);
        if (a <= 0 && glow <= 0) continue;
        for (c = 0; c < cols; c++) {
          i = r * cols + c;
          if (a > 0) {
            ctx.fillStyle = 'rgba(64,72,84,' + (RADAR[s.kind[i]] * s.grain[i] * a).toFixed(3) + ')';
            ctx.fillRect(pad + c * CELL + 0.8, y + 0.8, size, size);
          }
          if (s.changed[i] && glow > 0) {
            ctx.fillStyle = 'rgba(' + CHANGE + ',' + (0.9 * glow).toFixed(3) + ')';
            ctx.fillRect(pad + c * CELL + 0.8, y + 0.8, size, size);
          }
        }
      }
    }
    if (yOpt > -EDGE && yOpt < l.len + EDGE) satellite(ctx, l, yOpt, 1, false, t);
    if (t >= radarStart && yRad > -EDGE && yRad < l.len + EDGE) satellite(ctx, l, yRad, -1, true, t);
  }

  function draw(time) {
    for (var n = 0; n < lanes.length; n++) {
      var l = lanes[n];
      if (l.across && !manual && l.canvas.getBoundingClientRect().bottom < 0) continue;   /* the band has scrolled out of sight */
      drawLane(l, time);
    }
  }
  function clear() {
    lanes.forEach(function (l) { l.ctx.setTransform(1, 0, 0, 1, 0, 0); l.ctx.clearRect(0, 0, l.canvas.width, l.canvas.height); });
  }

  /* ---------- running, pausing */
  function tick(stamp) {
    raf = window.requestAnimationFrame(tick);
    if (stamp - last < 30) return;                             /* about thirty pictures a second is plenty */
    last = stamp;
    draw((stamp - origin) / 1000);
  }
  function start() {
    if (manual || raf || paused || motion.matches || document.hidden || !lanes.length) return;
    origin = origin || window.performance.now() - 400;
    raf = window.requestAnimationFrame(tick);
  }
  function stop() { if (raf) { window.cancelAnimationFrame(raf); raf = 0; } }
  function toggle() {
    paused = !paused;
    try { window.localStorage.setItem('passes', paused ? 'off' : 'on'); } catch (e) {}
    controls();
    if (paused) { stop(); clear(); } else start();
  }
  /* The footer is parsed after this script has started (the script must not wait for the visitor map
     above the footer), so its controls are looked up again once the whole page is there. */
  function controls() {
    note = note || document.getElementById('passes-note');
    if (!button) {
      button = document.getElementById('passes-toggle');
      if (button) button.addEventListener('click', toggle);
    }
    if (note) note.hidden = !lanes.length;
    if (button) button.textContent = paused ? 'Play' : 'Pause';
  }
  document.addEventListener('visibilitychange', function () {
    /* no drawing in a tab nobody is looking at, and no time passes there either */
    if (document.hidden) { stoppedAt = window.performance.now(); stop(); }
    else { if (stoppedAt && origin) origin += window.performance.now() - stoppedAt; stoppedAt = 0; start(); }
  });
  var resizing = 0, width = document.documentElement.clientWidth, height = window.innerHeight;
  window.addEventListener('resize', function () {
    window.clearTimeout(resizing);
    resizing = window.setTimeout(function () {
      var w = document.documentElement.clientWidth, h = window.innerHeight;
      /* a phone's address bar sliding away changes the height all the time: a band does not care */
      if (w === width && (h === height || (lanes[0] && lanes[0].across))) return;
      width = w; height = h;
      stop(); build(); start();
    }, 180);
  });
  if (motion.addEventListener) motion.addEventListener('change', function () { stop(); build(); start(); });

  build();
  start();
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', controls);
  if (manual) window.__passes = { draw: draw, rebuild: build, count: function () { return lanes.length; } };
})();
