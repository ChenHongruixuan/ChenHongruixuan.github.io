/* Satellites pass over this page.
   One images a strip of ground; a second one, carrying a different sensor, comes back
   over the same strip. The pixels that changed between the two passes stay lit for a while.

   Four sensors take turns, two per strip:
     a camera        true colour
     a radar         grey speckle, bright over buildings
     a multispectral imager   false colour, vegetation shown in red
     a lidar         points, larger where the ground stands higher

   Decoration only. On a wide screen it is drawn in the empty margins beside the text,
   one margin at a time: while a strip is being imaged on one side, the other side stays empty.
   On a narrow screen it is a thin band under the navigation bar. It never covers the text.

   Nothing moves until the reader asks for it: "Play animation" in the footer starts it,
   "Pause animation" stops it again, and the choice is remembered on the next visit.
   Where the reader asked the system for less motion, the button is not offered at all. */
(function () {
  'use strict';

  var CELL  = 7;        /* size of one image pixel on screen (CSS px) */
  var PAD   = 32;       /* room on both sides of the strip for the satellite itself */
  var SPEED = 70;       /* how fast a satellite travels (CSS px per second) */
  var TRAIL = 3.8;      /* how long an imaged row stays visible behind it (s) */
  var HOLD  = 7.0;      /* how long a changed pixel stays lit (s) */
  var EDGE  = 70;       /* satellites start and end this far outside the visible track */

  var INK = '58,93,122';                 /* the site's accent */
  var OPTICAL  = { water: [72, 132, 150, 0.50], veg: [118, 142, 78, 0.50], bare: [198, 176, 128, 0.48], built: [150, 108, 128, 0.54] };
  var SPECTRAL = { water: [48, 64, 112, 0.50], veg: [198, 80, 98, 0.52], bare: [170, 188, 180, 0.46], built: [92, 152, 172, 0.52] };   /* near-infrared shown as red */
  var RADAR    = { water: 0.05, veg: 0.19, bare: 0.12, built: 0.44 };   /* how strongly each surface answers the radar */
  var HEIGHT   = { water: 0, veg: 0.40, bare: 0.11, built: 0.82 };      /* what the lidar measures; water sends nothing back */
  var CHANGE   = '196,98,24';
  var PAIRS    = [['optical', 'radar'], ['spectral', 'lidar']];         /* who flies out, who comes back */

  var motion = window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)') : { matches: false };
  var note = null, button = null;         /* the Play / Pause button in the footer, and the line it sits in */
  var manual = !!window.__passesManual;   /* tests drive the clock themselves */
  var paused = true;                      /* off until the reader turns it on */
  try { paused = window.localStorage.getItem('passes') !== 'on'; } catch (e) {}
  var possible = false;                   /* is there a page to draw beside, and may things move? */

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
        grain[i] = 0.50 + 1.00 * hash(r, c, seed + 23);      /* radar speckle; also how much one height differs from the next */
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
  function lane(canvas, wid, len, cols, pad, across, n, scale, turns) {
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var w = across ? len : wid, h = across ? wid : len;      /* a band lies on its side */
    canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr);
    canvas.style.width = w + 'px'; canvas.style.height = h + 'px';
    canvas.setAttribute('aria-hidden', 'true');
    var pass = (len + 2 * EDGE) / SPEED;
    var period = 2 * pass + 0.8 + 0.5 + HOLD + 1.6 + 2.5;     /* out, back, changes held, a breath */
    return {
      canvas: canvas, ctx: canvas.getContext('2d'), dpr: dpr, across: across,
      wid: wid, len: len, cols: cols, pad: pad, rows: Math.ceil(len / CELL) + 1, scale: scale, n: n,
      pass: pass,                                             /* seconds one satellite needs to cross */
      period: period,
      round: turns * period,                                  /* the strips take turns: one works, the others wait */
      offset: n * period,                                     /* so the second margin starts when the first has gone quiet */
      index: -1, scene: null, pair: PAIRS[0], seed: 7 + n * 101
    };
  }
  function build() {
    lanes.forEach(function (l) { l.canvas.remove(); });
    lanes = [];
    document.documentElement.classList.remove('has-pass-band');
    var frame = document.querySelector('.container');
    possible = !!frame && !motion.matches;
    if (!possible || paused) { controls(); return; }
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
        lanes.push(lane(canvas, wid, vh, cols, PAD, false, n, 1.2, 2));
      });
    } else {
      /* narrow screen: one band across the top, under the navigation bar */
      var band = document.createElement('canvas');
      band.className = 'pass-band';
      frame.parentNode.insertBefore(band, frame);
      document.documentElement.classList.add('has-pass-band');
      lanes.push(lane(band, 5 * CELL + 22, vw, 5, 11, true, 0, 0.86, 1));
    }
    controls();
  }

  /* ---------- drawing (in lane coordinates: x across the track, y along it) */
  function satellite(ctx, l, y, dir, sensor, t) {
    var x = l.wid / 2, k = l.scale, p, ph;
    /* the line it is imaging right now */
    var x0 = l.pad - 5, x1 = l.wid - l.pad + 5, ly = Math.round(y) + 0.5;
    ctx.strokeStyle = 'rgba(' + INK + ',0.40)'; ctx.lineWidth = 1;
    if (sensor === 'radar') ctx.setLineDash([3, 3]);
    if (sensor === 'lidar') { ctx.setLineDash([0.1, 4]); ctx.lineCap = 'round'; ctx.lineWidth = 1.7; ctx.strokeStyle = 'rgba(' + INK + ',0.55)'; }
    ctx.beginPath(); ctx.moveTo(x0, ly); ctx.lineTo(x1, ly); ctx.stroke();
    ctx.setLineDash([]); ctx.lineCap = 'butt'; ctx.lineWidth = 1;
    if (sensor === 'spectral') {                              /* several bands, one after the other */
      ctx.strokeStyle = 'rgba(' + INK + ',0.20)';
      ctx.beginPath(); ctx.moveTo(x0, ly - 3 * dir); ctx.lineTo(x1, ly - 3 * dir); ctx.stroke();
    }

    ctx.save();
    ctx.translate(x, y);
    ctx.scale(k, k);
    if (dir < 0) ctx.rotate(Math.PI);                         /* nose first, whichever way it flies */
    ctx.lineWidth = 1.2 / k * (k < 1 ? 1 : 1.1); ctx.lineJoin = 'round';
    ctx.strokeStyle = 'rgba(' + INK + ',0.92)'; ctx.fillStyle = '#fbfaf7';
    function box(bx, by, bw, bh) { ctx.beginPath(); ctx.rect(bx, by, bw, bh); ctx.fill(); ctx.stroke(); }
    function ribs(xs, half) { ctx.beginPath(); xs.forEach(function (rx) { ctx.moveTo(rx, -half); ctx.lineTo(rx, half); }); ctx.stroke(); }
    if (sensor === 'optical') {
      box(-22, -4.5, 15, 9); box(7, -4.5, 15, 9);             /* two solar wings */
      ribs([-17, -12, 12, 17], 4.5);
      box(-5, -8, 10, 16);                                    /* body */
      ctx.beginPath(); ctx.arc(0, 8, 2.6, 0, Math.PI * 2); ctx.fill(); ctx.stroke();   /* telescope, looking ahead */
    } else if (sensor === 'radar') {
      box(-3.5, -15, 7, 30);                                  /* long radar antenna */
      box(-19, -4, 13, 8);                                    /* one solar wing */
      ribs([-14.5, -10.5], 4);
      for (p = 0; p < 2; p++) {                               /* its own pulses: radar brings its light with it */
        ph = ((t * 1.1 + p * 0.5) % 1);
        ctx.strokeStyle = 'rgba(' + INK + ',' + (0.55 * (1 - ph)).toFixed(3) + ')';
        ctx.beginPath(); ctx.arc(4, 0, 7 + ph * 13, -0.9, 0.9); ctx.stroke();
      }
    } else if (sensor === 'spectral') {
      box(-26, -4.5, 19, 9);                                  /* one long solar wing */
      ribs([-21.5, -17, -12.5], 4.5);
      box(-5, -8, 10, 16);                                    /* body */
      box(5, -3.5, 5.5, 7);                                   /* instrument on its other side */
      box(-4, 6.4, 8, 3.4);                                   /* a slit, not a round lens: it images one line at a time */
    } else {
      box(-17, -3.5, 10, 7); box(7, -3.5, 10, 7);             /* two short solar wings */
      ribs([-12, 12], 3.5);
      box(-5, -6.5, 10, 13);                                  /* body */
      ctx.fillStyle = 'rgba(' + INK + ',0.92)';               /* the laser */
      ctx.beginPath(); ctx.moveTo(0, 4.6); ctx.lineTo(2.3, 7); ctx.lineTo(0, 9.4); ctx.lineTo(-2.3, 7); ctx.closePath(); ctx.fill();
      for (p = 0; p < 3; p++) {                               /* its shots, one after another */
        ph = ((t * 1.5 + p / 3) % 1);
        ctx.fillStyle = 'rgba(' + INK + ',' + (0.75 * (1 - ph)).toFixed(3) + ')';
        ctx.beginPath(); ctx.arc(0, 11.5 + ph * 9, 1.05, 0, Math.PI * 2); ctx.fill();
      }
    }
    ctx.restore();
  }

  /* one image pixel as this sensor sees it */
  function paint(ctx, sensor, s, i, px, py, size, a) {
    var kind = s.kind[i], col, h;
    if (sensor === 'radar') {
      ctx.fillStyle = 'rgba(64,72,84,' + (RADAR[kind] * s.grain[i] * a).toFixed(3) + ')';
      ctx.fillRect(px, py, size, size);
    } else if (sensor === 'lidar') {
      h = HEIGHT[kind] * (0.5 + 0.5 * s.grain[i]);
      if (h <= 0) return;
      ctx.fillStyle = 'rgba(' + INK + ',' + ((0.20 + 0.58 * h) * a).toFixed(3) + ')';
      ctx.beginPath(); ctx.arc(px + size / 2, py + size / 2, 0.85 + 2.0 * h, 0, 6.2832); ctx.fill();
    } else {
      col = (sensor === 'spectral' ? SPECTRAL : OPTICAL)[kind];
      ctx.fillStyle = 'rgba(' + col[0] + ',' + col[1] + ',' + col[2] + ',' + (col[3] * s.tone[i] * a).toFixed(3) + ')';
      ctx.fillRect(px, py, size, size);
    }
  }

  function drawLane(l, time) {
    var ctx = l.ctx, t = time - l.offset, cols = l.cols, pad = l.pad;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.clearRect(0, 0, l.canvas.width, l.canvas.height);
    if (t < 0) return;
    if (l.across) ctx.setTransform(0, l.dpr, l.dpr, 0, 0, 0); else ctx.setTransform(l.dpr, 0, 0, l.dpr, 0, 0);
    var index = Math.floor(t / l.round); t -= index * l.round;
    if (t >= l.period) return;                                /* the other margin's turn */
    if (index !== l.index) {                                  /* new ground, and the other two sensors */
      l.index = index; l.scene = ground(l.rows, cols, l.seed + index * 13); l.pair = PAIRS[(index + l.n) % PAIRS.length];
    }
    var s = l.scene, out = l.pair[0], back = l.pair[1], backStart = l.pass + 0.8;
    var yOut = -EDGE + SPEED * t;                             /* the first satellite flies down (or across) the page */
    var yBack = l.len + EDGE - SPEED * (t - backStart);       /* the second comes back the other way */
    var r, c, i, y, age, a, size = CELL - 1.6;

    for (r = 0; r < l.rows; r++) {
      y = r * CELL;
      var tOut = (y + EDGE) / SPEED, tBack = backStart + (l.len + EDGE - y) / SPEED;
      age = t - tOut;                                         /* the first image, fading behind its satellite */
      if (age >= 0 && age < TRAIL) {
        a = Math.min(1, age / 0.2) * Math.pow(1 - age / TRAIL, 1.1);
        for (c = 0; c < cols; c++) paint(ctx, out, s, r * cols + c, pad + c * CELL + 0.8, y + 0.8, size, a);
      }
      age = t - tBack;                                        /* the second image, and what changed between the two */
      if (age >= 0) {
        a = age < TRAIL ? Math.min(1, age / 0.2) * Math.pow(1 - age / TRAIL, 1.1) : 0;
        var lit = age - 0.5, glow = lit < 0 ? 0 : lit < 0.3 ? lit / 0.3 : lit < HOLD ? 1 : Math.max(0, 1 - (lit - HOLD) / 1.6);
        if (a <= 0 && glow <= 0) continue;
        for (c = 0; c < cols; c++) {
          i = r * cols + c;
          if (a > 0) paint(ctx, back, s, i, pad + c * CELL + 0.8, y + 0.8, size, a);
          if (s.changed[i] && glow > 0) {
            ctx.fillStyle = 'rgba(' + CHANGE + ',' + (0.9 * glow).toFixed(3) + ')';
            ctx.fillRect(pad + c * CELL + 0.8, y + 0.8, size, size);
          }
        }
      }
    }
    if (yOut > -EDGE && yOut < l.len + EDGE) satellite(ctx, l, yOut, 1, out, t);
    if (t >= backStart && yBack > -EDGE && yBack < l.len + EDGE) satellite(ctx, l, yBack, -1, back, t);
  }

  function draw(time) {
    for (var n = 0; n < lanes.length; n++) {
      var l = lanes[n];
      if (l.across && !manual && l.canvas.getBoundingClientRect().bottom < 0) continue;   /* the band has scrolled out of sight */
      drawLane(l, time);
    }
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
    stop();
    origin = 0;                                                /* every start begins with the first pass */
    build();                                                   /* paused: the strips are taken away altogether */
    start();
  }
  /* The footer is parsed after this script has started (the script must not wait for the visitor map
     above the footer), so its button is looked up again once the whole page is there. */
  function controls() {
    note = note || document.getElementById('passes-note');
    if (!button) {
      button = document.getElementById('passes-toggle');
      if (button) button.addEventListener('click', toggle);
    }
    if (note) note.hidden = !possible;
    if (button) button.textContent = paused ? 'Play animation' : 'Pause animation';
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
