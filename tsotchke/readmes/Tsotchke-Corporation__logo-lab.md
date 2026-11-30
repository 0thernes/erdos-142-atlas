# Logo Lab

Minimal Vite runner for the Mobius material lab JSX experiment.

## Requirements

- Node.js 24 LTS
- npm
- Google Chrome for the Playwright smoke test

## Commands

```sh
npm install
npm run dev
npm run build
npm test
```

Run the app at `http://127.0.0.1:5173`. The original baseline loads by default. `npm run build` writes a static GitHub Pages artifact to `docs/` with relative asset paths, so it can be served from a repository Pages subpath. The build also copies `public/.nojekyll` into `docs/.nojekyll`.

The runner panel is collapsible, and enabling `ASCII rendering` reveals collapsible ASCII control groups. Hover any runner, ASCII, or Mobius material-lab control to see the native browser tooltip for what the control changes in the render.

The ASCII overlay samples the active scene canvas and uses controls adapted from the neighboring `three-ascii` Acerola demo: presets, edge/fill toggles, edge thresholds, exposure, attenuation, base blend, fog falloff/offset, cell size, frame rate, opacity, and glyph/paper colors. The glyph arrays match `three-ascii` exactly. The sampler changes grid density with cell size while the output canvas keeps the source scene aspect ratio. The visible ASCII output is drawn to a canvas; each glyph color follows the three-ascii composite rule by mixing the configured glyph color with the sampled scene color through `Base blend`, which defaults to `1`.

The Mobius material-lab controls live in their own collapsible `Mobius controls` section inside the runner panel, styled like the ASCII control groups. Those controls are not sampled into the ASCII pass; only the active scene canvas is converted. The runner stores the selected variant, ASCII enabled state, ASCII control settings, and collapsible menu state in `localStorage` so those settings survive refreshes. Each Mobius material-lab variant also persists its own geometry, material, background, post-processing, and panel settings in `localStorage`; uploaded background images are saved when they fit browser storage. The current runner storage key is versioned as `logo-lab:runner-state:v3`.

The material lab can save named local logo presets. Enter a `Preset name`, use `Save preset`, then recall that snapshot from `Saved presets`; selecting a preset applies its geometry, material, background, and render settings back into the live controls. Presets are stored in `localStorage` under the current browser origin.

When `Material scope` is set to `Per Möbius face`, the flat block-end faces can be shown or hidden with `Block end caps`. When those end caps are visible, they get their own editable material profile separate from the Mobius strip face materials.

The Mobius material-lab variants include UVs on the generated surfaces and caps. Iridescent materials use a small generated thickness texture so the `Iridescence min nm` and `Iridescence max nm` controls both affect the visible color sweep instead of only the maximum thickness feeding Three.js.

The generated starfield background is deterministic from the starfield seed and renders a denser sky: 12,000 varied stars, brighter additive flares, soft nebula haze, and three faint galaxy patches. Texture-mapped background images are horizontally corrected for the interior sphere view, so uploaded images with text read normally.

The `Logo rotation` sliders rotate the Mobius object around X, Y, and Z. The `Skybox rotation` sliders rotate generated or uploaded background images around X, Y, and Z, including the environment reflection direction.

The `Render pixel size` slider lowers the internal WebGL/post-processing buffer resolution from `1x1` to `10x10` without changing the visible canvas size or aspect ratio. Values above `1x1` use pixelated canvas scaling so the reduced-resolution render stays crisp.

Control state is also mirrored into the URL as a `state=` query parameter, with `variant=` kept readable. Copying or bookmarking the current URL restores runner, ASCII, menu, and material-lab settings before `localStorage` fallback is used. Material profile arrays are packed as a common base plus per-index overrides to keep links practical while preserving per-face/per-block edits. Uploaded image payloads are not embedded in shared URLs; image-mode links fall back to a non-image background while local refresh persistence still uses `localStorage` when possible.

The Playwright smoke test uses `?smoke=1` to reduce geometry only during automated validation.
