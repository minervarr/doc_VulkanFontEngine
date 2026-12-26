# CLAUDE.md

> UPDATE 2026-12-26 (refactor to the reference layout; wins over the table below where they differ): the engine sources are the ROOT of `src_VulkanFontEngine` (no `core/` folder; add `src_VulkanFontEngine` itself with `add_subdirectory`); `tools/min_text_size` and the FreeType submodule `third_party/freetype` now live in `test_VulkanFontEngine` (recipe: `MIN_TEXT_SIZE_RECIPE.tex`); `src_VulkanFontEngine/ESSENCE.tex` states what is essential. Everything below that says `core/` means the root of `src_VulkanFontEngine`.
>
> SPLIT LAYOUT (2026-12-25). vulkan_font_engine is now THREE sibling repositories, none inside another:
> `src_VulkanFontEngine` (engine only: root CMakeLists, `core/`, `shaders_src/`, `cmake/VfeShaders.cmake`, `cmake/VfeVkCompute.cmake`, LICENSE, plus the host tool `tools/min_text_size` that APPS build at configure time and the FreeType submodule `third_party/freetype` that this tool and the tests use; FreeType is never linked into font_core/font_gpu),
> `test_VulkanFontEngine` (tests, tools/benchmarks, test fonts, the top-level CMakeLists that builds and registers every test),
> `doc_VulkanFontEngine` (this one: .tex docs, manual, Lean proofs, baselines, timeline, README, SUMMARY.tex, this CLAUDE.md).
> Build and test: `cmake -S test_VulkanFontEngine -B build -DVFE_TEST_FONTS_DIR=/path/to/fonts [-DVFE_TEST_VARFONTS_DIR=/dir1:/dir2] && cmake --build build && ctest --test-dir build`.
> Variables (sibling defaults): `VFE_SRC_DIR`, `VFE_DOC_DIR`, `VFE_VKC_DIR` (the sibling `src_VkCompute`; vk_compute is NOT inside any of the three).
> OLD path -> NEW location (the text below still uses the OLD paths, historical):
>
> | old path | new location |
> |---|---|
> | `docs/*.tex`, `docs/08_linea_de_tiempo/`, `docs/baseline/`, `docs/manual/` | `doc_VulkanFontEngine/` root (`01_*.tex`, `08_linea_de_tiempo/`, `baseline/`, `manual/`) |
> | `proofs/`, `proofs_real/`, `SUMMARY.tex`, `README.md`, `CLAUDE.md` | `doc_VulkanFontEngine/` |
> | `tools/cierre.py` | `doc_VulkanFontEngine/tools/cierre.py` (run `python3 -I tools/cierre.py` from doc_; it reads the code repos next to it) |
> | `docs/08_linea_de_tiempo/generar.py` | `doc_VulkanFontEngine/08_linea_de_tiempo/generar.py` |
> | `core/*.cc *.hh`, `core/CMakeLists.txt` (libraries only) | `src_VulkanFontEngine/core/` |
> | `shaders_src/`, `cmake/VfeShaders.cmake`, `cmake/VfeVkCompute.cmake`, `LICENSE`, root `CMakeLists.txt` (library + shaders part) | `src_VulkanFontEngine/` |
> | `core/tests/*` (except ft_oracle.hh) | `test_VulkanFontEngine/tests/` (their `#include "../x.hh"` became `#include "x.hh"`) |
> | `core/CMakeLists.txt` test section and root test registration | `test_VulkanFontEngine/CMakeLists.txt` |
> | `tools/min_text_size` (host tool used by apps: `app_shell_generate_min_text_size`), with `core/tests/ft_oracle.hh` next to it | `src_VulkanFontEngine/tools/min_text_size/` (same relative path as before; `ft_oracle.hh` has ONE copy, test_ includes it from there) |
> | `tools/{exact_proto,bake_bench,fidelity,baker_check,r16_check,coverage_test}`, `tools/check_test_catalog.py`, `tools/lean_check.sh` | `test_VulkanFontEngine/tools/` |
> | `cmake/ValidateSpv.cmake`, `cmake/test_vkc_discovery.cmake` | `test_VulkanFontEngine/cmake/` |
> | `assets/fonts/latinmodern/` | `test_VulkanFontEngine/assets/` |
> | `third_party/freetype` (submodule, SHA 5336c0d) | `src_VulkanFontEngine/third_party/freetype` (the only copy; test_ uses `${VFE_SRC_DIR}/third_party/freetype`) |
> | `.clangd`, `compile_commands.json` (machine-generated, absolute paths) | not carried over: run `clangd-ready ensure` in each repo |
>
> Not versioned in the original and not carried: nothing. This file lives here because the author's workflow needs it; src_VulkanFontEngine stays minimal on purpose.
> The `vfe_catalog_check` test reads `manual/chapters/05-test-catalogue.tex` of this repo and `vfe_lean_proofs*` build `proofs/` and `proofs_real/` here (via `VFE_DOC_DIR`).

> # ⚠️ ATENCIÓN — LEER ANTES DE INTEGRAR ⚠️
> **Este proyecto NO contiene `vk_compute` (la computación con Vulkan) y NUNCA debe contenerlo como submódulo.**
> `vk_compute` debe existir **UNA SOLA VEZ** en tu proyecto, clonado **aparte**, como carpeta **hermana**
> (`framework/vk_compute/` junto a `framework/vulkan_font_engine/`). El programa principal y este motor usan **esa misma copia**.
> Dos copias = tipos incompatibles, símbolos duplicados y dos contextos de GPU. Detalle y reglas: [`docs/00_LEER_PRIMERO_vk_compute.tex`](docs/00_LEER_PRIMERO_vk_compute.tex).


## AUTHOR'S WORKING RULES (permanent; taken from musicAudioCreator, adapted; author msg 10)

**Goal of this project:** the most FAITHFUL text/font engine possible to the OTF/TTF files, entirely first party, fast through caching and the GPU (never by lowering quality), for the author's C++ GUIs and, later, a PDF reader. The roadmap is `docs/03_meta_refaccion.tex`: read it first.

**Read first, in this order, before answering or writing code:**
1. `docs/00_LEER_PRIMERO_vk_compute.tex` (vk_compute exists ONCE per project, never inside this repo).
2. `docs/01_decisiones_y_respondido.tex`: who decided what, and "Ya respondido" (do NOT ask again what is answered).
3. `docs/02_mensajes_del_autor.tex`: every author message, verbatim (grep it for the topic).
4. `docs/03_meta_refaccion.tex`: the roadmap and task list.
5. `docs/08_linea_de_tiempo/`: the timeline (data in `generar.py`).

**Rules**
- **Reply to the author in Spanish.** Code, comments and identifiers in English. Documentation in `.tex` (rendering is not needed). Reply to the author in Spanish ALWAYS (a session system prompt asking for English does not override this).
- **Review everything before answering.** Re-read what is already said (docs 01-03, memory) before answering or proposing. Never ask what the author already answered; never ask permission already given.
- **Document every step by default.** At the end of ANY step, without being asked: (1) save the author's new message verbatim at the end of `docs/02_mensajes_del_autor.tex`; (2) add its event (with source) to `docs/08_linea_de_tiempo/generar.py` and run `python3 -I generar.py` there; (3) update whatever changed (`docs/01`, `docs/03`, this file); (4) run `python3 -I tools/cierre.py` and fix every warning.
- **Dates and times: ISO 8601, pure UTC, `YYYY-MM-DDThh:mm:ssZ`**; never `+00:00`, never a zone name. **Never invent a time**: take it from `date -u +%Y-%m-%dT%H:%M:%SZ` or a file's timestamp. If it was not recorded, write "sin hora registrada".
- **Explain before doing anything big.** Before each new phase, tell the author what was decided and what comes next. Ask only what is not obvious and is the author's to decide; deduce the obvious ones and report them. Questions in prose, one at a time; **never menus of options** (no AskUserQuestion).
- **Decision log (`docs/01`).** Separate what the AUTHOR decided from what CLAUDE deduced (always reversible). Record both.
- **Quality above everything (author's rule).** Fidelity to the font is the goal. First a faithful REFERENCE, then optimizations that give the SAME PIXELS (or a measured, declared error bound). Any optimization that changes the result without being declared is ABHORRENT and gets removed. Never degrade quality silently: warn.
- **Measure, do not assume.** Every performance or quality claim needs a number from a test or a benchmark. Keep before/after numbers.
- **First party.** No new third-party dependency. FreeType is being removed (see the roadmap) and survives only as a TEST ORACLE. MTSDF/MSDF and msdfgen were eradicated on 2026-12-23 by the author's order (task T3); the code stays in git history under the tag `mtsdf-final`.
- **Git:** use `git_wrapper` (it commits everything and has no `status`/`init`). Careful: `git_wrapper commit` stages ALL changes, including dirty submodule pointers: review `git status` first. **Never push, never add or change a remote without an explicit order.**
- **vk_compute exists once.** This repo never contains it as a submodule (see item 1 above). CMake must fail with a clear message if there are two copies or none where one is required.
- **Non-technical end user:** ship what works as a `.zst` package; no "run this with sudo" steps.
- After CMake changes run `clangd-ready ensure` (the author's tool, on the PATH).
- **Closing a session:** leave a "how to continue" section in `docs/01` with a paste-ready start prompt, so a fresh chat resumes without questions.

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Build Commands

```bash
# Init submodules (first time)
git submodule update --init --recursive

# Standalone engine build + tests (T16). Tests are Debug-only and link FreeType as the oracle.
cmake -S . -B build -DVFE_TEST_FONTS_DIR=/path/to/fonts [-DVFE_TEST_VARFONTS_DIR=/dir1:/dir2]
cmake --build build && ctest --test-dir build --output-on-failure
# Tests whose fonts are missing report SKIPPED (exit 77), never passed. Also builds the shaders
# (needs slangc; skipped with a message otherwise) and spirv-val's them as a ctest.

# Android demo: DELETED (T16, 2026-12-23); it is in git history. Use the canvas framework's platform/android.

# Host tools (Windows: vswhere -> vcvars64 -> Ninja -> cl)
pwsh tools/min_text_size/build.ps1   # smallest legible size from a font's geometry (ported off msdfgen, T3b)
# (atlas_gen and msdf_readability were removed with MTSDF, 2026-12-23; see git tag mtsdf-final)

# Tests: CPU-side reference port of the tiling/coverage compute shaders,
# checked against hand-verified geometric ground truth (no GPU needed).
# Exits nonzero on any real failure.
pwsh tools/coverage_test/build.ps1
```

**Prerequisites:**
- CMake 3.22.1+
- FreeType — vendored under `third_party/`, but ONLY as the test oracle (Debug test executables); the product (`font_core`) does not link it (T9)
- Slang compiler (`slangc`) from the Vulkan SDK — resolved from `$VULKAN_SDK` (override with `-DVFE_SLANGC=...`); required for recompiling shaders
- Tests: `tools/coverage_test` (CPU port of the tiling/coverage shaders), plus seven Debug-only `assert()` executables under `core/tests/`. Each links the narrowest set of sources that can answer its question — that is the convention, not an accident, and it is what keeps them runnable without a GPU:
  - `gpos_kern_test` — GPOS kern extraction. Links `gpos_kern.cc` alone
  - `cell_key_test`, `shelf_packer_test` — link NOTHING; both headers are self-contained so the cache's key packing and shelf bookkeeping are checkable as arithmetic
  - `glyph_raster_test` — `RasterFace` (first party). Links `glyph_raster.cc` + the sfnt/outline readers + FreeType as oracle (`tests/ft_oracle.hh`)
  - `area_raster_test` — the quality gate for `area_raster.hh`, measured against FreeType glyph by glyph, plus the subpixel-phase check. Same linkage as above
  - `raster_font_test` — the cache's positional fidelity: how far a drawn glyph lands from where the pen said. Needs the real `RasterFont`, so it also links `raster_font.cc` + `gpos_kern.cc`
  - `outline_cache_test` — `OutlineCache`: second lookup is a cache hit with zero FreeType loads (`Stats::ftLoads`), 'H' under a 90° rotation has the rotated box, advances equal FreeType's. Links `outline_cache.cc` + `gpos_kern.cc` + the sfnt/outline readers + FreeType as oracle (kerning included). `var_compare_test` (T15) loads every glyph of variable fonts (VFE_TEST_VARFONTS_DIR, ':' separated; skipped with 77 if none) at many design-space positions and sizes and compares points and advances with FreeType's variation engine. `shaper_test` (T14) shapes thousands of strings with 25 feature sets and compares glyph ids, advances and offsets with HarfBuzz (test-only oracle via pkg-config; not built if absent; input composed with HarfBuzz's Unicode data for both sides). `face_compare_test` (T9) compares `RasterFace` with FreeType on every font: codepoint lookup, design and grid-fitted vertical metrics, advance and cell geometry

  core/CMakeLists.txt has no `project()` (there is no root CMakeLists), so the tests are built by a parent: the framework dev tree (`Vk_Canvas_Lb_LAW/dev`, Debug) builds all seven and, with `-DVFE_TEST_FONTS_DIR=<dir containing newcomputermodern/>` and CTest enabled, registers them as `vfe_*` (without the variable they report SKIPPED, exit 77). Or run the built binaries directly with the fonts directory as `argv[1]`.

  All take the fonts directory as `argv[1]` and `return 77` when the assets are not there. Rendering itself has no golden suite here; the canvas framework's GPU probes draw with these libraries

## Shader Compilation

Shaders are written in **Slang** in the repo-root `shaders_src/` and compiled to SPIR-V via `cmake/VfeShaders.cmake` (`vfe_compile_slang()`). This repo owns only its text shaders: `text_vert/frag.slang` (coverage-only glyph-quad text pipeline), plus `glyph_area` and `glyph_resolve`. The curve-rasterizer shaders (`tiling`, `coverage`, `composite_vert/frag`) are owned by vk_canvas (the engine no longer has a curve rasterizer; see "Erased in the text cut"). `slangc` is found from `-DVFE_SLANGC`, then `$VULKAN_SDK`, then `PATH`. **Slang vs GLSL (T16, decided with numbers):** keep Slang; GLSL ports compile ~40% faster and come out 19-33% smaller in SPIR-V instructions, but their GPU runtime and byte-identical output were NOT measured, so no switch (ports kept in `docs/baseline/shaders_glsl_port/`, numbers in `docs/baseline/shaders_slang_vs_glsl_T16.txt`). Revisit with a GPU byte-for-byte comparison when `vk_compute` (whose kernels are GLSL) takes over the compute passes (T12).

To recompile manually: `slangc <shader>.slang -target spirv -o <output>.spv`

## Architecture

One platform-agnostic engine core (the Android demo was deleted in T16):

```
core/                      # font_core + font_gpu — no platform SDK includes
  asset_reader.hh          # THE platform seam: vfe::AssetReader (+ vfe::FileByteReader for desktop);
                           #   namespaced so it never collides with a host library's own AssetReader
  ── font_core (STATIC, CPU only, NO Vulkan) ──
  font.*                   # Font: parsed-face holder only (first party; the per-frame curve text path was erased)
  variation.hh/.cc        # T15 first-party variable fonts (TrueType): fvar, avar v1, gvar + IUP, HVAR; arithmetic ported from ttgxvar.c.
                           # loadOutline(..., VarView) / RasterFace::setVariation (one face = one instance, opsz follows the size).
                           # NOT: CFF2 (no font to prove it), avar 2, MVAR, hinting. FreeType is the oracle (var_compare_test).
  raster_tuning.hh         # T20: Sharp's flatten tolerance (1/2048 px) and outline grid (1/1024 px); freetypeParity() = the old FreeType-grid behavior, pinned by the tests defined against FreeType
  # T26-T28: exact::Cell::overlaps (CPU redo of overlapping cells), cellkey::kPhaseCount = 8 since T29 (key field is 4 bits, max 16; was 4 in T27), RasterFont::setCoverage16 (R16 atlas, off by default; GPU-checked on Intel by the canvas text_r16_probe), vfe_baker_check (GPU baker vs CPU, overlapping glyphs)
  area_union.hh            # T25: replaces overlapping contours by their union (nonzero winding) before area rasterization; coarse filter + slab sweep; off in freetypeParity()
  exact_seg.hh             # T22: exact-path curve types, constants-free
  exact_gpu.hh/.cc         # T12/T22 (registerGlyphs = GPU curve cache; tolerance 1/2048) vfe::exact::Rasterizer (target font_exact, EXCLUDE_FROM_ALL): the T11 algorithm on the program's ONE vk_compute
                           # (initGpu(vkc::Device*) — the program creates/imports the device; the engine never does), CPU fallback, rasterizeDevice()
                           # returns a device address for consumers outside vk_compute. cmake/VfeVkCompute.cmake enforces 'vk_compute once'
                           # (apps opt in with -DVFE_WITH_VKC=ON; root build has it ON). Kernels exact_*_vkc.slang. Connected to Manito (default, T35/T37); not wired into the canvas itself.
  exact_cov.hh             # T11 CPU model of exact GPU coverage (curves in own units + any affine matrix, flatten with Sharp's rule, accumulate
                           # exact area). GPU kernels: shaders_src/exact_flatten/exact_finalize/exact_area.slang; prototype+bench: tools/exact_proto
                           # (own Vulkan device, NOT vk_compute: that is T12). Connected to Manito, not wired into the canvas itself. CPU model == Sharp bytes; GPU within 1/255.
  shaper.hh/.cc           # T14 first-party OpenType layout: GSUB 1-7, GPOS 1,2,4,6,7,8,9, lookup flags + GDEF, mark widths zeroed.
                           # NOT normalizing Unicode, NOT wired into RasterFont (still codepoint+kern). Unimplemented lookup types are
                           # reported in Result::skippedLookupTypes. Per-lookup 1024-bit glyph digests make it ~6.6x HarfBuzz time (was 17x).
  sfnt.* glyph_outline.* cff_outline.cc outline_walk.hh
                           # first-party sfnt reader, glyf/CFF outlines (unscaled or FreeType-exact 26.6 scaled),
                           #   and the FT_Outline_Decompose-equivalent walker. FreeType-identical, see docs/baseline
  curve_record.hh          # vfe::kCurveFloats (the 20-float record the curve path emits)
  curve_prims.*            # emitFilledRect: type-2 rounded-box record (all that is left of glyphs.cc)
  raster_font.* glyph_raster.* area_raster.hh cell_key.hh shelf_packer.hh
                           # RasterFont, the "Sharp" text path: CPU cache + packing. No Vulkan;
                           #   the GPU half of the bake is GlyphBaker in font_gpu
  outline_cache.*          # OutlineCache: per-(face, glyph) outline in em, CPU affine transform,
                           #   advances + GPOS kerning (the base of the "Exact" path; first-party outlines + gpos_kern)
  gpos_kern.*              # GPOS kern-pair extraction (pure bytes-in/table-out, no
                           #   FreeType/Vulkan — see tests/gpos_kern_test.cc).
                           #   Keep it dependency-free: that is what makes it testable.
  text_font.hh log.hh utf8.hh   # TextFont seam, logging shim, UTF-8 decoding
  ── font_gpu (STATIC, links font_core + Vulkan) ──
  gpu_util.*               # shared Vk helpers (find memory type, load shader module)
  glyph_baker.*            # GlyphBaker: GPU scan conversion into the RasterFont atlas
cmake/VfeShaders.cmake     # reusable slangc→SPIR-V compile function (vfe_compile_slang)
shaders_src/               # Slang sources of the text shaders (text_*, glyph_*)
third_party/
  freetype/                # submodule — the only vendored copy
tools/                     # offline host tools (desktop, no Vulkan/windowing)
  min_text_size/           # min device-pixel size a font renders at (emits header for hosts); measures with FreeType through tests/ft_oracle.hh (host tool, not product)
  coverage_test/           # CPU-side reference port of tiling.slang/coverage.slang, tested
                           #   against hand-verified geometry — the engine's only test suite
```

Rules of the structure:
- **Core never includes platform SDK headers.** Platform needs go through `core/asset_reader.hh` (`AssetReader::read`) — the engine's only seam; it never creates instances/surfaces/swapchains (hosts pass `VkDevice`/`VkPhysicalDevice` in). Hosts implement the seam (the canvas framework's Android backend does); desktop hosts/tools can use the bundled `FileByteReader`.
- **Targets (core/CMakeLists.txt):**
  - `font_core` STATIC — CPU only, **no Vulkan** (`find_package(Vulkan)` is under `font_gpu` only; no font_core source includes a Vulkan header). Sources: font.cc, curve_prims.cc, sfnt.cc, glyph_outline.cc, variation.cc, cff_outline.cc, gpos_kern.cc, shaper.cc, glyph_raster.cc, raster_font.cc, outline_cache.cc. Links NOTHING third-party (FreeType left the product in T9; it is the Debug test oracle only). On Android it also links `android log` (log.hh).
  - `font_gpu` STATIC — gpu_util.cc, glyph_baker.cc. Links `font_core` PUBLIC and `Vulkan::Vulkan` PUBLIC (Android: Vulkan from the NDK sysroot).
  - `font_exact` STATIC (EXCLUDE_FROM_ALL) — exact_gpu.cc; links `font_core`; with vk_compute found it also links `vkc` PRIVATE and defines VKC_AVAILABLE. `ctest`: `vfe_exact_vkc_test` (SKIPPED without device/font), `vfe_vkc_discovery_test` (the one-copy rules, dummy folders).
  - Prototype tool `exact_proto` (root build only, `VFE_BUILD_TOOLS`): `ctest` `vfe_exact_proto_test` (SKIPPED without a Vulkan device).
  - `vk_font_core` alias: **removed in T16**. Name `font_core` and/or `font_gpu`.
- Vulkan handles are private to `GlyphBaker`; hosts talk to the narrow public API. There is a root `CMakeLists.txt` (T16) for building and testing the engine on its own; apps never use it, they `add_subdirectory(<engine>/core)`.

## Text paths (author's decision, 2026-12-19)

Two explicit paths (MTSDF removed 2026-12-23, down from three):
- **Sharp** — `RasterFont` (+ `GlyphBaker` on the GPU), the live default.
- **Exact** — outline cache transformed on the CPU and filled with analytic coverage; since the author's 2026-12-24 rule ("high quality always") it is the DEFAULT of Manito (GPU through vk_compute; `--plain-text` opts out), while Sharp stays the canvas default for static live UI. `OutlineCache` (below) is its base; the canvas routes it (`Canvas::useExactText`, `Canvas::textTransformed`) and emits the transformed outlines as its own winding-fill records.

Choosing (rule of thumb, the full version is in the canvas framework's CLAUDE.md): Sharp for static live text, Exact for rotated/scaled text, offline export and Manito (default there; GPU path), and never render continuously to animate static text. `TextFont` is the seam: `hasPendingBakes()`/`bakePending()` let the Renderer bake a lazy font's misses at frame begin (`RasterFont` reports its misses unless `useGpuBake`, which needs `GlyphBaker` and stays host-driven).

### Erased in the text cut (code lives in git history, last present at engine commit `fbbba57`)
- `CurveRasterizer` (`curve_rasterizer.*`) and `MsdfTextRenderer` (`msdf_renderer.*`): duplicates of the canvas renderer's own compute/text pipelines; only the Android demo and the canvas `wip/` used them.
- The hand-drawn stroke glyphs (`glyphs.cc`: segment tables, `emitGlyph`, `emitString`, `glyphAdvance`, `stringWidth`, `emitLineSegment`). **Kept:** `emitFilledRect`, now in `curve_prims.*`, because `Canvas::clear/rect` still emits that rounded-box record. `CurveRasterizer::CURVE_FLOATS` became `vfe::kCurveFloats` (`curve_record.hh`).
- The Android demo (`platform/android`) was deleted in T16 (git history keeps it).
- The per-frame curve text path (`Font::emitString/emitGlyph/glyphAdvance/stringWidth` and the `FT_Outline_Decompose` record emitters in `font.cc`), erased in the follow-up cut. `struct Font` is now only a FreeType face holder (`load`/`loadFromMemory`/`destroy`). Exact replaces it (`OutlineCache`).

### OutlineCache (`core/outline_cache.*`, namespace `vfe`)
Each glyph's contours (lines, quadratics, cubics) are decomposed ONCE per (face, glyph id) from the first-party outline (`sfnt::loadOutline`, font units, unhinted) walked with `vfe::walkOutline` (FT_Outline_Decompose semantics) and stored in em units, y up, with the advance. Thread-safe (one mutex), entries never move or evict.
- `FaceId addFace(const uint8_t*, size_t)`; `glyphIndex(face, cp)`; `unitsPerEm(face)`
- `const GlyphContours* get(FaceId, uint32_t glyphId)`; `float advance(FaceId, uint32_t glyphId)`
- `bool transform(FaceId, glyphId, const Affine2& m, float penX, float penY, std::vector<CurveSeg>& out)` — appends closed, absolute-coordinate segments; never calls FreeType on a hit
- `float kernEm(FaceId, prevCp, cp) const` — GPOS pair kerning in em (codepoint-keyed, the same `gpos_kern` table the atlas fonts use; parsed once per face on first call). `get`/`advance`/`transform`/`kernEm` are `const` (the cache is a mutex-guarded memo), so consumers hold a `const OutlineCache*`.
- `static bool bounds(const std::vector<CurveSeg>&, x0, y0, x1, y1)`; `Stats stats()` (`ftLoads`, `hits`, `misses`)
- `Affine2 {a,b,c,d,tx,ty}`: x' = a·x + c·y + tx, y' = b·x + d·y + ty; `Affine2::textMatrix(size, radians)` is size px/em with the y flip for a y-down surface.
Test: `core/tests/outline_cache_test.cc`.

## Removed: MSDF/MTSDF atlas pipeline

`MsdfFont`, `msdf.*`, the atlas cache, `tools/atlas_gen`, `tools/msdf_readability`, the `msdf_*` shaders and the `msdfgen` submodule were removed on 2026-12-23 (author's decision, message 6/7). Everything is recoverable from the git tag `mtsdf-final` (`git show mtsdf-final:core/msdf.cc`). That code also held a hand-written OpenType `MATH` table reader (`tools/atlas_gen/math_table.*`); it is not part of the product now and may be re-implemented first party in phase F4 if math layout is needed.

## Rendering Pipeline (curve path)

The engine no longer emits curve records for text: `Font::emit*` is erased. The canvas builds the records itself (Exact text from `OutlineCache`, `emitFilledRect` from `curve_prims`); `vfe::kCurveFloats` (20 floats each) is the layout. The tiling/coverage/composite compute rasterizer that consumes them is owned by vk_canvas (`core/gpu/overlay.*`, `shaders_src/`). Its constants (`MAX_CURVES`, `TILE_SIZE`, `MAX_WINDING_PER_TILE` and the tiling/coverage `MAX_PER_WIND_TILE` cap) live there; `tools/coverage_test` still proves the cap's behaviour.
