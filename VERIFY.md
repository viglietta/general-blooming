# Checking the proof

**Giovanni Viglietta** · [Research announcement](README.md) · [Geometric model](MODEL.md)

## Main results

The entry point is [Results.lean](Results.lean), in the namespace `GeneralBlooming`. Both theorems of the [announcement](README.md#main-results) are stated here.

| Lean declaration | Statement |
| --- | --- |
| [`theorem_one`](Results.lean#L51) | Two ten-vertex polyhedra have nets admitting no blooming. One has 10 triangles and 3 quadrilaterals, the other has 16 triangles. Each has a fixed triple of faces among which any flattening forces a collision. |
| [`theorem_two`](Results.lean#L194) | General blooming is PSPACE-complete under each contact rule for polygonal faces, convex faces, triangular faces and the bounded variant. The folded surface is homeomorphic to the unit sphere. |
| [`geometric_input_test`](Results.lean#L102) | The finite validity checks are equivalent to the geometric conditions, including the topology of the surface. Both checks run in polynomial time. |
| [`geometric_languages`](Results.lean#L113) | The geometric statements and the languages in `pspace_complete` agree on every binary word. |
| [`restrictions`](Results.lean#L160) | The triangular variant requires 3 vertices per face. The bounded variant allows at most 12 vertices per face and at most 4 faces per folded vertex. |
| [`polygon_input_verification`](Results.lean#L128) | The validity test for subdivided faces takes polynomial time. Acceptance requires a motion preserving all distances within each whole face and testing contact on the subdivision diagonals. |
| [`polygon_reduction`](Results.lean#L137) | Both geometric reductions produce instances without subdivision diagonals. The answers agree in the polygonal and convex models. |
| [`input_verification`](Results.lean#L213) | Validity is decidable in polynomial time. Malformed words are rejected. A file is accepted by the blooming decision procedure precisely when it is valid and a motion exists. |
| [`common_reduction`](Results.lean#L220) | For each variant, one polynomial-time reduction works for all contact rules. Its output always passes the validity test and the folded surface bounds a ball. |
| [`no_blooming`](Results.lean#L228) | A polyhedron with triangular faces has a net admitting no blooming. The two drawings have integer coordinates, and no two folded faces are coplanar. |

## Contributions and sources

| Part | Description |
| --- | --- |
| [Original contributions](Results.lean) | We construct nets admitting no blooming for polyhedra with 13 convex faces and 16 triangular faces, respectively. We prove PSPACE-completeness for continuous blooming with simultaneous hinge rotations. One construction uses triangles. The other has at most 12 sides per face and at most 4 faces per vertex. The polynomial-space algorithm for deciding whether a motion exists also handles non-convex faces given by subdivisions. |
| Shared work | The [constraint-logic reduction](Bridge/SourceHardness.lean) comes from [net reconfiguration](https://github.com/viglietta/net-reconfiguration). Its machine simulation and graph construction are included in [Bridge](Bridge/) and [SingleCut](SingleCut/). |
| Adapted proofs | Three [modules in Bridge](licenses/README.md#adapted-proofs) adapt Robert D. Barish’s proofs of stack-machine simulation. Seven modules adapt [LeanCanny](licenses/CannyNotice.md) definitions and proofs for encoding polynomial sign conditions. |
| Bundled libraries | The [Vendor](Vendor/) directory contains the required parts of Robert D. Barish’s formalization, Mathlib and its supporting libraries. See [sources and licenses](licenses/README.md). |

## Offline verification

The [release archive](https://github.com/viglietta/general-blooming/releases/download/proof/general-blooming.zip) and the [repository](https://github.com/viglietta/general-blooming) contain the same sources, including the libraries, their licenses and the Lake configuration. The [SHA-256 checksum](https://github.com/viglietta/general-blooming/releases/download/proof/SHA256SUMS) refers to `general-blooming.zip`.

With Lean 4.37.1 installed, run the following command in the project directory.

```sh
lake build
```

The build requires no downloads. A first build may take several hours. Set `LEAN_NUM_THREADS` to `1` before starting Lake to limit parallel compilation.

[Audit.lean](Audit.lean) checks the axiom dependencies of all theorems in [ReplayOrder.txt](ReplayOrder.txt), including the main results. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. Lake runs this check as part of the build.

For an optional, independent check of the compiled declarations, run

```sh
lake env lean -j1 --run Replay.lean
```

[Replay.lean](Replay.lean) checks the import order and replays the declarations through the Lean kernel in batches. It uses the compiled libraries as dependencies. Neither command requires a network connection, Python or a JavaScript runtime. The five [widget resources](licenses/README.md#static-widget-files) are read by Lean as text.

## Guide to the formal proof

### The examples in Theorem 1

The [sphere criterion](Topology/GateSphereProof.lean) applies directly to both examples. In each, the proof identifies three faces and shows that every continuous flattening forces a collision between two of their relative interiors.

[LockConclusion.lean](Examples/LockConclusion.lean) gives two files in the same integer input format as Theorem 2. [LockFile.lean](Examples/LockFile.lean) identifies the face and net coordinates after decoding. [Incidence.lean](Examples/Incidence.lean) verifies the incidence conditions, vertex links, hinge trees and vertex counts. [SepTable.lean](Examples/SepTable.lean) and [Sep.lean](Examples/Sep.lean) turn integer separation tests into statements about the full polygons. The verification uses the [finite genus-zero conditions](MODEL.md#the-folded-surface).

[NumericInit.lean](Examples/NumericInit.lean) verifies the initial inequalities for both examples. [ExtractDefs.lean](Examples/ExtractDefs.lean) defines a flattening with arbitrary coplanar final positions. [Extract.lean](Examples/Extract.lean) identifies the three faces. The proof follows points in horizontal sections of these faces and shows that their order cannot change without an interior collision. See [StripMoving.lean](Examples/StripMoving.lean), [SmallStripPath.lean](Examples/SmallStripPath.lean) and [LockOrder.lean](Examples/LockOrder.lean).

### Input and motion

[LiteralCode.lean](Proof/LiteralCode.lean) defines the binary representation of a list of convex cells with integer coordinates. [WeldValid.lean](Proof/WeldValid.lean) defines the problem with subdivisions, and [GateProblem.lean](Proof/GateProblem.lean) covers the three variants in which each face is a single cell. In each case we define `accepted`, the language of valid files, and `problem`, the language of valid files admitting a blooming. The main theorem concerns the second language.

[FiniteDrawing.lean](Blooming/FiniteDrawing.lean) gives the conditions on the continuous motion of each material point. [CoordStrictMotion.lean](Blooming/CoordStrictMotion.lean) implements the immediate separation rule. The formal parameters are described in the [geometric model](MODEL.md#contact-during-the-motion).

### Verification of the drawings

A point $(x,y,z)$ is represented by the vector $(1,x,y,z)$, so an affine inequality on points becomes a homogeneous linear inequality on vectors. The [polar construction](Proof/GateGeoPolar.lean) gives a finite family of inequalities describing the [convex hull](Proof/GateGeoHull.lean) of a set of vertices. We can therefore search for a point in two cells that violates an inequality for the hull of their shared vertices.

To test whether the intersection is a common face, consider a chord of the first polygon with an interior point in the second polygon. Both ends of the chord must then belong to the second polygon. We apply the same test with the polygons interchanged. The [chord calculation](Proof/GateGeoChord.lean) uses two vectors of four coordinates, regardless of the number of vertices. The [cost proof](Proof/GateGeoPolarCost.lean) includes the arithmetic on the input bits.

| Verification step | Lean sources |
| --- | --- |
| Subdivisions and the rigid placement of adjacent cells | [WeldValidShape.lean](Proof/WeldValidShape.lean) · [WeldValid.lean](Proof/WeldValid.lean) |
| The cells and their intersections | [GateSurfaceDef.lean](Proof/GateSurfaceDef.lean) · [GateSurface.lean](Proof/GateSurface.lean) |
| Edge incidences, vertex links and Euler characteristic | [GateSphere.lean](Proof/GateSphere.lean) · [GateLinkTest.lean](Proof/GateLinkTest.lean) |
| The tree of hinges and retained vertices | [GateNet.lean](Proof/GateNet.lean) · [GateGeoContact.lean](Proof/GateGeoContact.lean) |
| Face sizes and vertex degrees | [GateBounds.lean](Proof/GateBounds.lean) · [GateGeometry.lean](Proof/GateGeometry.lean) |
| Polynomial-time recognition and rejection of invalid inputs | [GateDecision.lean](Proof/GateDecision.lean) · [GateVerification.lean](Proof/GateVerification.lean) |

### Hardness

[SourceHardness.lean](Bridge/SourceHardness.lean) reduces a polynomial-space computation to the question of reversing a marked edge. The two geometric reductions produce the coordinates of the same vertices on the polyhedron and in the net. The running time includes writing every bit of both drawings.

| Step | Lean sources |
| --- | --- |
| Controlling the bending of the triangular blades | [SolverWingStableRig.lean](Blooming/SolverWingStableRig.lean) · [SolverFanBallInverse.lean](Blooming/SolverFanBallInverse.lean) |
| Opening the triangular shell | [SolverBookHingePositive.lean](Blooming/SolverBookHingePositive.lean) |
| Choosing rational coordinates and controlling perturbations | [GridIndexedGeometry.lean](Proof/GridIndexedGeometry.lean) · [AxisUniform.lean](Proof/AxisUniform.lean) |
| Computing the triangular net and checking the vertex links | [IntegerTriangleFileWriter.lean](Proof/IntegerTriangleFileWriter.lean) · [GateTriLinks.lean](Proof/GateTriLinks.lean) |
| Developing the panels and the strips of the second construction | [StripSwingTrace.lean](Proof/StripSwingTrace.lean) · [StripSwingChart.lean](Proof/StripSwingChart.lean) |
| Bounding the vertex degrees and writing the second net | [StripArchiveValence.lean](Proof/StripArchiveValence.lean) · [GateTwelve.lean](Proof/GateTwelve.lean) |
| Validity, geometry and size of both outputs | [GateOutputs.lean](Proof/GateOutputs.lean) |

### A further example obtained from the reduction

The [triangular reduction](Proof/GateOutputs.lean) produces a valid integer file on every input. Apply it to a language in PSPACE and a word outside that language. The resulting file gives a polyhedron and a net for which even a motion allowing all contacts involving a boundary point is impossible. The proof uses a one-bit word rejected by the [integer decoder](Proof/LiteralMembership.lean).

### The geometry of an arbitrary input

[ChartSphereIff.lean](Topology/ChartSphereIff.lean) proves the sphere criterion in both directions for a finite surface decomposed into polygons. [GateSphereProof.lean](Topology/GateSphereProof.lean) applies it to the actual folded coordinates. [WeldCellRelative.lean](Topology/WeldCellRelative.lean) and [WeldCellDecision.lean](Topology/WeldCellDecision.lean) identify the relative interiors of the whole faces and give the corresponding motion criterion.

### Membership in PSPACE

For a non-convex face we [prove rigidity](Proof/WeldPatch.lean) across any number of subdivision diagonals and [identify the interior](Proof/WeldFaces.lean) of the face. We compile [rigidity](Proof/WeldRigid.lean) and [contact](Proof/WeldContacts.lean) into polynomial sign conditions. [WeldPath.lean](Proof/WeldPath.lean) proves that paths satisfying these conditions correspond to motions of the cut surface. [WeldMembership.lean](Proof/WeldMembership.lean) proves the upper bound, and [WeldComplete.lean](Proof/WeldComplete.lean) proves completeness.

For the variants without subdivisions, the [polynomial-time input test](Proof/GateVerification.lean) is followed by the [motion decision](Proof/LiteralMembership.lean) on valid files. [CompileWord.lean](Blooming/CompileWord.lean) expresses the motion question as a path problem defined by polynomial sign conditions. [SolverRelayMembership.lean](Blooming/SolverRelayMembership.lean) gives the polynomial-space decision procedure. [IntegerValidated.lean](Proof/IntegerValidated.lean) combines the upper bound and both reductions.

The main geometric step is the reduction to [connectivity on compact sets](Blooming/SolverContactRadiusDecide.lean). The proof constructs [samples](Blooming/SolverRelaySamples.lean) in the slices and [continuous curves](Blooming/SolverRelaySections.lean) between them. The proofs of [soundness](Blooming/SolverRelaySound.lean) and [completeness](Blooming/SolverRelayLift.lean) relate the recursive search to existence of a path.

The complexity statements use [polynomial running time](Vendor/Complexity/Classes.lean) and [polynomial space](Bridge/Space.lean) on a tape machine.

[Research announcement](README.md) · [Geometric model](MODEL.md) · [Sources and licenses](licenses/README.md)
