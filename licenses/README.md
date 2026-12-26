# Sources and licenses

The licenses below cover the respective third-party materials. No license is granted here for the author’s original contributions.

## Bundled libraries

The distribution contains the imported libraries under [Vendor](../Vendor) and the adapted LeanCanny files under [Blooming](../Blooming). Source headers and the accompanying licenses give the respective attributions. Versions below identify the source snapshots.

| Library | Revision | Included license |
| --- | --- | --- |
| [Robert D. Barish, Convex Polyhedron Edge Unfolding Complexity](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5) | [677dfa5392cb](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5) | [Barish.txt](Barish.txt) |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | [58f6e1abecd1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | [Mathlib.txt](Mathlib.txt) |
| [Plausible](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) | [a8bf4891aaf6](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) | [Plausible.txt](Plausible.txt) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c) | [bb1df0f7eae8](https://github.com/leanprover-community/LeanSearchClient/tree/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c) | [LeanSearchClient.txt](LeanSearchClient.txt) |
| [ImportGraph](https://github.com/leanprover-community/import-graph/tree/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4) | [f0ec96a5dd1e](https://github.com/leanprover-community/import-graph/tree/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4) | [ImportGraph.txt](ImportGraph.txt) |
| [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4/tree/b73b2425e20b658d63cd5ae2ed30be6348834470) | [b73b2425e20b](https://github.com/leanprover-community/ProofWidgets4/tree/b73b2425e20b658d63cd5ae2ed30be6348834470) | [ProofWidgets.txt](ProofWidgets.txt) |
| [Aesop](https://github.com/leanprover-community/aesop/tree/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2) | [ca855b22e68c](https://github.com/leanprover-community/aesop/tree/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2) | [Aesop.txt](Aesop.txt) |
| [Qq](https://github.com/leanprover-community/quote4/tree/18f91fdfbd847b5caa9f53cab0431d61a070bb7e) | [18f91fdfbd84](https://github.com/leanprover-community/quote4/tree/18f91fdfbd847b5caa9f53cab0431d61a070bb7e) | [Qq.txt](Qq.txt) |
| [Batteries](https://github.com/leanprover-community/batteries/tree/18769424d1fbdc9c879be31a1c59d2f3aa5622b1) | [18769424d1fb](https://github.com/leanprover-community/batteries/tree/18769424d1fbdc9c879be31a1c59d2f3aa5622b1) | [Batteries.txt](Batteries.txt) |

## Adapted proofs

Seven local modules starting with [CannySyntax](../Blooming/CannySyntax.lean) and ending with [CannyInterface](../Blooming/CannyInterface.lean) adapt the [LeanCanny](https://github.com/edemaine/lean-canny/tree/970f28a5ecefc1327402ade16c068aa4b1b2c183) query definitions and encodings. See the [change log and credits](CannyNotice.md) and [Apache 2.0 license](CannyLICENSE).

[Complexity](../Vendor/Complexity) and [ConvexUnfolding](../Vendor/ConvexUnfolding) come from Barish's formalization. [RegTools.lean](../Vendor/ConvexUnfolding/Nets/Registered/RegTools.lean) contains an adapted selection of registered list operations and their imports.

[BoxController.lean](../Bridge/BoxController.lean), [BoxSimulation.lean](../Bridge/BoxSimulation.lean) and [GuardedMacros.lean](../Bridge/GuardedMacros.lean) adapt proofs of stack-machine simulation. See the [modification notice](Bridge.txt). The [Bridge](../Bridge) and [SingleCut](../SingleCut) modules incorporate the relevant reduction from the author's [net reconfiguration project](https://github.com/viglietta/net-reconfiguration).

## Static widget files

[Vendor/widget/js](../Vendor/widget/js) contains the five text resources included by the imported ProofWidgets modules. The [ofRpcMethod.js](../Vendor/widget/js/ofRpcMethod.js) bundle includes code from [react-fast-compare](https://github.com/FormidableLabs/react-fast-compare). Its [MIT notice](react-fast-compare.txt) is included here. Lean reads the files as strings. No JavaScript runtime or package installation is required for verification.

The [pinned Lean toolchain](../lean-toolchain), including its standard library and Lake, is the only external installation needed. It is distributed separately.

[Research announcement](../README.md) · [Checking the proof](../VERIFY.md)
