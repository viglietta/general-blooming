# Blooming of polyhedra with triangular faces is PSPACE-complete

**Giovanni Viglietta** · Research announcement and Lean 4 formalization

If we cut the surface of a polyhedron along some of its edges and lay it out in the plane in one piece, without overlaps, we obtain a *net*. Each uncut edge acts as a hinge.

A *blooming* is a continuous motion of the cut surface from the polyhedron to its prescribed net, keeping the faces rigid and their interiors disjoint. We consider **general bloomings**, in which any number of hinges may turn simultaneously. A hinge may stop partway, reverse direction or turn past the flat position.

In 1999, [Biedl, Lubiw and Sun](https://www.cccg.ca/proceedings/1999/fp16.pdf#page=8) gave an example of a net that admits no blooming. Their [polyhedron](https://cs.uwaterloo.ca/~alubiw/papers/net-fold.pdf#page=10) has non-convex faces and is obtained by thickening an open chain of rigid bars that cannot be straightened without self-intersection. In 2005, they [asked](https://cs.uwaterloo.ca/~alubiw/papers/net-fold.pdf#page=11) for the complexity of deciding whether a net of rigid faces can be folded to prescribed dihedral angles without self-intersection.

## Main results

We assume that the uncut edges join the faces in a tree and that, in the prescribed net, the only contacts between faces are those forced by the hinges.

**Theorem 1.** There is a polyhedron of genus zero with **13 convex faces** that has a net admitting no blooming. There is also such a polyhedron with **16 faces, all triangular**. In both examples no two faces are coplanar, and the polyhedron and its net can be chosen with integer vertex coordinates.

The [first example](Examples/README.md) has 10 triangles and 3 quadrilaterals. Both polyhedra have 10 vertices. In each example, we can specify three faces such that every continuous flattening forces the interiors of two of them to intersect. To the best of the author’s knowledge, these are the first examples of nets of polyhedra with convex faces that admit no blooming.

We answer the complexity question of Biedl, Lubiw and Sun when both drawings are given by their vertex coordinates.

**Theorem 2.** Given a polyhedron of genus zero and a net of it, deciding whether the net admits a blooming is **PSPACE-complete**, even if every face is a triangle and all vertex coordinates in both drawings are integers.

Theorem 2 also holds for polyhedra with convex faces of at most 12 sides each and at most 4 faces meeting at each vertex, again with integer coordinates in both drawings. For polyhedra with convex faces, reducing the maximum number of faces at a vertex from 4 to 3 would [force the polyhedron itself to be convex](https://www.mdpi.com/2073-8994/4/1/1#sec3-symmetry-04-00001).

In each construction, the same reduction works under [three different rules governing contact during the motion](MODEL.md#contact-during-the-motion). On a positive instance there is a blooming in which, at every positive time, the only contacts are those required in the net. On a negative instance every motion to the net forces two face interiors to meet, even if we allow all contacts involving a boundary point.

[Geometric model](MODEL.md) · [Complete Lean sources](https://github.com/viglietta/general-blooming/releases/download/proof/general-blooming.zip) · [Verification instructions](VERIFY.md) · [Citation](CITATION.cff)

## Proof strategy

### The two examples

The reduction in Theorem 2 already gives examples of nets that admit no blooming. For Theorem 1 we use a much smaller construction. Five consecutive faces form a strip. Even if we remove the other eight faces and let all four hinges turn freely, the strip cannot be flattened.

To see why, hold the middle face fixed. A horizontal plane cuts it in a segment. In this plane we track an interior point of each end face. Initially the two points lie on opposite sides of the line through the segment. By following their positions during the motion, we show that before the strip can lie flat, either one of the points must touch the segment or the two end faces must cross.

Dividing the three quadrilaterals into triangles gives the second example, after a small perturbation to avoid coplanar faces. Two of the new hinges lie in the strip. They allow the strip to bend in ways that were impossible before. We make the middle triangle so tall and narrow that the directions of the hinges in the strip stay nearly parallel throughout the motion. This gives enough control over the two moving points for the same argument to apply.

### Encoding a sequence of reversals

We reduce from a variant of [Nondeterministic Constraint Logic](https://erikdemaine.org/papers/NCL_TCS/). The input is a directed graph with constraints on the edges entering each vertex. A move reverses one edge while preserving all the constraints. The question is whether a specified edge can ever be reversed.

We use two rows of long, narrow hinged plates, which we call *blades*. Each blade in one row passes close to every blade in the other row. Its tilt represents a number. The signs of these numbers encode the directions of the edges.

At selected crossings, we shape the blades so that they collide if their tilts lie in certain forbidden intervals. The crossings are arranged near a saddle surface. Its opposite curvatures in the two directions allow a single convex blade to participate in several such tests.

### Simultaneous rotations

A continuous motion may bring several tilts to zero at the same instant. How can we recover a sequence of moves, each reversing just one edge?

We arrange that, as long as the blades avoid collisions and stay within their initial range of motion, **every assignment of signs to the zero entries gives a legal state**. Hence we can pass from any one of these assignments to any other by changing one sign at a time.

To reach the net, the blades must leave this range. We prove that the first exit yields a legal sequence reversing the specified edge. Conversely, given such a sequence, we can move the blades through it and then open the mechanism.

### The two constructions

Simply dividing a blade into triangles introduces new hinges along the diagonals. The blade might bend just enough to slip past another blade. We use some of the unused crossings to detect such bending. If the bend becomes too large, two individual triangles collide before the mechanism can escape.

To close the surface, we place a second copy of the assembly a short distance behind the first and join the two copies along the rim by strips of triangles. In the net, only one strip remains attached to both copies. The other strips can be swung out of the way before the blades begin to move.

The second construction uses polygonal faces. We divide the supports into chains of small panels. Blades near opposite ends of a group prevent a panel from turning too far in either direction. This allows us to bound both the number of sides of a face and the number of faces at a vertex.

### Integer coordinates in both drawings

Even a triangle with integer vertices in space need not admit a planar realization with rational coordinates. For instance, the triangle with vertices $(1,0,0)$, $(0,1,0)$ and $(0,0,1)$ has area $\sqrt{3}/2$, whereas a triangle with rational coordinates in the plane has rational area.

In the triangular construction we choose rational vertex coordinates and rational unit normals to the face planes. This lets us lay out the faces in the plane by rational transformations, starting from one triangle and following the hinge tree. We bound how far each vertex can move without changing the answer to the blooming problem.

Moving the vertices of a polygon separately might destroy its planarity. In the second construction we therefore choose the supporting planes first. We also choose the slope of each strip along the rim so that the square roots in the calculation of its flat position cancel.

In either case a single dilation makes both drawings integral. We prove a polynomial bound on the number of bits required to write all the coordinates.

### Deciding whether a blooming exists

In [uninterrupted sequential blooming](https://github.com/viglietta/sequential-blooming), each hinge is folded or flat between moves. Here an intermediate position can have every hinge at a different angle.

A non-convex face is given as a union of convex polygons. Preserving distances across each diagonal keeps the entire face rigid. Testing the interiors of the individual polygons for collisions, however, could miss a contact along a diagonal. We prove that the interior of the face consists of the interiors of the polygons together with the interiors of the diagonals.

We describe a position by the coordinates of its vertices. Rigidity, the hinge constraints and the absence of collisions can be expressed by polynomial equations and inequalities. A blooming corresponds to a continuous path through the legal positions.

The algorithm reduces the path problem to searches on compact sets. It slices a set at selected values of one coordinate and follows continuous curves of sample points between consecutive slices. When two curves end at different points of the same slice, the algorithm can ask recursively whether those points are connected within the slice. That question has one fewer free coordinate.

There can be far too many sample points to store. We prove that the algorithm can refer to them by short addresses and recover the necessary information about their coordinates in polynomial space.

## An open question

Does every net of a **convex polyhedron** admit a blooming? [Demaine et al.](https://erikdemaine.org/papers/Blooming_GC/) proved that every such net can be refined by additional cuts to obtain one that admits a blooming. Here the cuts are fixed throughout the motion.

## Guide to the formal proof

For both theorems, Lean proves that the union of the folded polygons is homeomorphic to the unit sphere. For every input satisfying the local surface and net conditions, Lean proves the equivalence of this property with [Euler’s formula](MODEL.md#the-folded-surface). Every surface produced by either reduction also bounds a ball. A [geometric proof of Theorem 1](Examples/README.md) and the [coordinate construction](Examples/Coordinates.md) are available separately.

| Subject | Lean sources |
| --- | --- |
| Main results | [Theorem 1](Results.lean#L51) · [Theorem 2](Results.lean#L194) |
| The two examples in Theorem 1 | [LockConclusion.lean](Examples/LockConclusion.lean) · [Verify13.lean](Examples/Verify13.lean) · [Verify16.lean](Examples/Verify16.lean) |
| Genus zero and the interiors of subdivided faces | [GateSphereProof.lean](Topology/GateSphereProof.lean) · [WeldCellRelative.lean](Topology/WeldCellRelative.lean) |
| The three faces among which a collision must occur | [Extract.lean](Examples/Extract.lean) · [LockOrder.lean](Examples/LockOrder.lean) |
| Integer coordinates and the decision problem | [LiteralCode.lean](Proof/LiteralCode.lean) · [GateProblem.lean](Proof/GateProblem.lean) |
| Subdivisions of non-convex faces | [WeldValidShape.lean](Proof/WeldValidShape.lean) · [WeldFaces.lean](Proof/WeldFaces.lean) |
| Continuous motion and contacts | [FiniteDrawing.lean](Blooming/FiniteDrawing.lean) · [CoordStrictMotion.lean](Blooming/CoordStrictMotion.lean) |
| Verification of the folded surface and the net | [GateVerification.lean](Proof/GateVerification.lean) · [GateGeometry.lean](Proof/GateGeometry.lean) |
| The two geometric constructions | [GateOutputs.lean](Proof/GateOutputs.lean) |
| Polynomial-space algorithm and completeness | [SolverRelayMembership.lean](Blooming/SolverRelayMembership.lean) · [WeldComplete.lean](Proof/WeldComplete.lean) |

## Verification and acknowledgments

The repository and the [offline archive](https://github.com/viglietta/general-blooming/releases/download/proof/general-blooming.zip) include the proofs and all library sources. With Lean 4.37.1 installed, run `lake build` in the project directory. The [verification guide](VERIFY.md) describes the axiom checks and the optional kernel replay.

The proof uses the constraint-logic reduction from our work on [net reconfiguration](https://github.com/viglietta/net-reconfiguration) and the model of computation from [Robert D. Barish’s formalization](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5). The encoding of path problems adapts definitions and proofs from [LeanCanny](licenses/CannyNotice.md).

[Contributions and sources](VERIFY.md#contributions-and-sources) · [Licenses](licenses/README.md)

The author used OpenAI Codex to formalize and check the proof.
