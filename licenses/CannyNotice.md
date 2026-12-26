# LeanCanny interface and license

The seven files below adapt the syntax, semantics and binary encoding of
[LeanCanny at 970f28a5ecefc1327402ade16c068aa4b1b2c183](https://github.com/edemaine/lean-canny/tree/970f28a5ecefc1327402ade16c068aa4b1b2c183).
The upstream Apache License 2.0 is reproduced verbatim in [CannyLICENSE](CannyLICENSE).
The source headers preserve the original copyright notices.

Copyright © 2026 lean-canny contributors. The rose-tree encoding credits
Christian Reitwiessner (2026). The integer codecs credit Samuel Schlesinger
(2025 and 2026). Those three upstream files identify their adaptation of
Complexitylib revision `add0aca8ee0d71e68969f2cb45cf91554a50f787`.

## Changes for continuous blooming

The local filenames are relative to the Lean source directory. The upstream
paths are relative to its `LeanCanny/` directory. The local files retain the
original declaration namespaces. Headers mark the adaptations and identify the included license. The files use ordinary imports and local namespaces in the same style as the geometric proofs, without module visibility annotations. The toolchain is Lean 4.37.1 throughout.

| Local file | Upstream file | Additional changes |
| --- | --- | --- |
| `CannySyntax.lean` | `ETR/Syntax.lean` | Omitted the multivariate polynomial conversion, its evaluation lemma and the corresponding import. |
| `CannyProblem.lean` | `Connectivity/Problem.lean` | Definitions and proofs retained. |
| `CannyData.lean` | `Encoding/Data.lean` | Shortened the introductory comment. |
| `CannyNatBits.lean` | `Encoding/NatBits.lean` | Retained the decoding definitions and the proofs they need for canonical natural numbers. Imported `Mathlib.Data.Nat.Bits` and qualified `Nat.pow_succ`. |
| `CannyBinaryNatCode.lean` | `Encoding/BinaryNatCode.lean` | Proved the length identity directly by binary induction. |
| `CannyEncoding.lean` | `ETR/Encoding.lean` | No further changes. |
| `CannyInterface.lean` | `Connectivity/Encoding.lean` | Used the project’s `Complexity.Word` and `Complexity.Language` from `Complexity.Classes`. Rewrote point and whole-space language membership as predicates and added `point_iff_decode`. |

## Scope

Import `CannyInterface` for `LeanCanny.Connectivity.PointQuery`,
`PointQuery.Reachable`, the canonical encoder and decoder,
`point_encode_mem_iff` and `point_iff_decode`. The query describes a path in a semialgebraic set
between uniquely specified endpoints. The included proofs establish the
meaning of the query and its encoding. The machine theorem
`pointLanguage_mem_PSPACE` and its dependencies remain outside this interface.
No connectivity decision theorem is assumed here.
