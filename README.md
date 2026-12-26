> # ⚠️ ATENCIÓN — LEER ANTES DE INTEGRAR ⚠️
> **Este proyecto NO contiene `vk_compute` (la computación con Vulkan) y NUNCA debe contenerlo como submódulo.**
> `vk_compute` debe existir **UNA SOLA VEZ** en tu proyecto, clonado **aparte**, como carpeta **hermana**
> (`framework/vk_compute/` junto a `framework/vulkan_font_engine/`). El programa principal y este motor usan **esa misma copia**.
> Dos copias = tipos incompatibles, símbolos duplicados y dos contextos de GPU. Detalle y reglas: [`docs/00_LEER_PRIMERO_vk_compute.tex`](docs/00_LEER_PRIMERO_vk_compute.tex).

> **Status (2026-12-23):** the Android demo (`platform/android/`) was **deleted** (T16); it drove `CurveRasterizer`
> and the text renderer, both erased in the text cut, and lives in git history. Use the canvas framework's `platform/android`.
> The engine is `font_core` (CPU, no Vulkan, nothing third-party) plus `font_gpu` (Vulkan). The old `vk_font_core`
> alias is gone: link `font_core` and/or `font_gpu` by name. Standalone build and tests: see the root `CMakeLists.txt`.

<img width="720" height="1640" alt="screenshot" src="https://github.com/user-attachments/assets/42aa92f5-ea06-420d-8dfd-45df8ca71c4c" />
## License

Copyright (C) 2026 nava.

This library is free software: you can redistribute it and/or modify it under
the terms of the GNU Affero General Public License as published by the Free
Software Foundation, either version 3 of the License, or (at your option) any
later version. See the [`LICENSE`](LICENSE) file for the full text.

It is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY;
without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR
PURPOSE. See the GNU Affero General Public License for more details.

Note: the FreeType source (submodule `third_party/freetype/` of `test_VulkanFontEngine`) remains under
its own FreeType License (FTL) / GPLv2 terms, which are GPLv3-compatible.
