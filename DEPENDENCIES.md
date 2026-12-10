# Dependencies

Lean is fixed at 4.35.0. Mathlib and its public packages retain their original exact revisions. The local companion code is bundled as source, with no compiled private artifacts. Package names, module namespaces and import paths are preserved. The TOML Lake files use local paths for companion dependencies. The top-level manifest records their complete resolved graph.

| Package | Source location or public revision |
| --- | --- |
| `lean-symplectic-orthogonal` | `vendor/lean-symplectic-orthogonal` |
| `baileyKeatingHaar` | `vendor/lean-symplectic-orthogonal/vendor/bailey-keating` |
| `distinguishedPainleve` | `vendor/distinguishedPainleve` |
| `exchangeableArrays` | `vendor/exchangeableArrays` |
| `lean-inverse-Wishart` | `vendor/lean-inverse-Wishart` |
| `leanISDE` | `vendor/leanISDE` |
| `SineBetaBKT` | `vendor/SineBetaBKT` |
| `laguerrePilot` | `vendor/laguerrePilot` |
| `jointMoments` | `vendor/jointMoments` |
| `cauchyMoments` | `vendor/cauchyMoments` |
| `orbitalBetaRandomEntireCompat` | `vendor/orbitalBetaRandomEntireCompat/compat/random-entire` |
| `huaPickrellDiffusions` | `vendor/huaPickrellDiffusions` |
| `leanInterlacingDiffusions` | `vendor/leanInterlacingDiffusions` |
| `lean-orbital-beta` | `vendor/lean-orbital-beta` |
| `matrixBougerol` | `vendor/matrixBougerol` |
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

Each bundled Lean file is identified by its content and executable-token digest in [verification/lean-sources.json](verification/lean-sources.json). The bundled packages supply Haar integration, inverse-Wishart and Bessel processes, Hankel determinants, Painlevé equations, interlacing arrays, diffusions and the supporting harmonic analysis.
