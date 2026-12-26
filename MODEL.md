# Geometric model

**Giovanni Viglietta** · [Research announcement](README.md) · [Checking the proof](VERIFY.md)

## The two drawings

We specify a polygonal face by subdividing it into convex polygons along diagonals between its vertices. We call the resulting polygons *cells*. A convex face can be given by a single cell. For example, a non-convex quadrilateral can be given by two triangles sharing its interior diagonal.

The [input](Proof/LiteralCode.lean) lists the cells. For each vertex of each cell it gives a pair of triples of signed binary integers. The first triple gives the position on the polyhedron and the second gives the position in the net, with last coordinate zero. The input includes the subdivision itself. The verifier does not have to find a triangulation from a boundary description.

Each cell is the convex hull of its listed vertices, so their order within a cell is immaterial. There are no repetitions in either drawing of a cell. Every listed vertex is an extreme point, and the cell is planar and has positive area. The distance between each pair of its vertices is the same in both drawings. [This condition extends to a rigid placement of the entire cell.](Proof/GateGeoFacts.lean)

When two cells share a side and lie in the same plane on the folded surface, their common side is a *diagonal* of the subdivision. In Lean this is called a [seam](Proof/WeldBase.lean). Two cells belong to the [same face](Proof/WeldFaces.lean) if one can pass from one to the other across a sequence of such diagonals. Every diagonal must be retained in the net. All distances between vertices on opposite sides of a diagonal must be the same in both drawings.

| Decision problem | Allowed faces |
| --- | --- |
| [`Welded.problem`](Proof/WeldValid.lean) | Faces may be non-convex. There is no bound on face sizes or vertex degrees. |
| [`Gate.problem .general`](Proof/GateProblem.lean) | Each face is a single convex cell, with no bound on face sizes or vertex degrees. |
| `Gate.problem .triangular` | Every face is a triangle. |
| `Gate.problem .bounded` | All faces are convex, each has at most 12 sides, and at most 4 faces meet at each vertex. |

The last three variants use no subdivision diagonals. On such inputs the [two definitions of blooming agree](Proof/WeldComplete.lean).

In the variants without subdivisions, every vertex belongs to at least 3 faces. Accordingly, the code tests for 3 or 4 incident faces in the bounded variant. The lemma [`restrictions`](Results.lean) proves the equivalence with the bound of 4.

## The folded surface

Two distinct cells are disjoint or meet in a common vertex or a whole side of both polygons. Cells meeting only at a vertex may be coplanar.

We use a finite description of a connected, closed, genus-zero polyhedral surface. The [incidence conditions](Proof/GateShape.lean) and [vertex links](Proof/GateLinks.lean) are checked on the actual folded coordinates.

* At each vertex of a cell, exactly two other cells share sides of that cell through the vertex. They use distinct sides. Thus every side is shared with exactly one other cell.
* The cells incident to a vertex form a single cycle around it.
* The numbers of vertices, edges and cells satisfy $V-E+F=2$, counting the diagonals as edges.

The tree condition for the net ensures connectivity. [GateGeometry.lean](Proof/GateGeometry.lean) relates the incidences computed from the vertex lists to the geometry of the polygons.

Under the local conditions and the net condition, Euler’s equation holds if and only if the union of the folded cells is homeomorphic to the unit sphere in three-dimensional space. [GateSphereProof.lean](Topology/GateSphereProof.lean) proves this equivalence for arbitrary inputs. It applies whether or not some of the cells are joined along subdivision diagonals.

The [two reductions](Proof/GateOutputs.lean) also prove directly that the folded surface bounds a ball. For every output they give compatible homeomorphisms of a closed ball and its boundary onto a solid and its surface. The test for an arbitrary input uses the finite conditions above.

## The net

The net determines which sides are retained. Two cells are joined along a side if they have two distinct vertices in common in the plane. A retained side between different faces is a *hinge*. A retained diagonal lies inside one face and cannot turn.

In the [prescribed net](Proof/GateNet.lean), the graph whose vertices are the cells and whose edges are the retained sides is a tree. Contracting the edges corresponding to diagonals gives the tree of faces joined by hinges. The intersection of any two cells in the plane must be the convex hull of their common planar vertices. Two vertices that coincide must be copies of the same folded vertex, and every retained side on the path between their cells must contain that vertex.

For example, if the two hinges of a path of three triangles meet at a vertex of the middle triangle, the first and last triangles necessarily share that vertex in the net. In contrast, if two copies of a cut vertex are free to separate, they must occupy different positions in the net.

## Contact during the motion

Every point of each face follows a continuous path. The faces remain rigid and the hinges remain joined. No order of rotation is prescribed. A hinge may stop, reverse direction or turn through the flat position. The formalization uses the time interval from 0 to 4, with the folded surface at time 0 and the net at time 4.

| Rule | Requirement |
| --- | --- |
| Interior | The relative interiors of distinct faces stay disjoint. Contact involving a boundary point is allowed. |
| Original contact | Two points may coincide only if they occupied the same position on the folded polyhedron. |
| Immediate separation | At every positive time, two points coincide if and only if they coincide in the prescribed net. |

The [motion definition](Blooming/FiniteDrawing.lean) applies to the cells. We additionally require the [whole face](Proof/WeldFaces.lean) to remain rigid. We prove that preserving distances across each individual diagonal suffices for [rigidity of the entire face](Proof/WeldPatch.lean).

The base policy `openFaces` forbids contact between cell interiors. To apply this rule to whole faces, we include the interior of each subdivision diagonal in the collision test. We prove that a point belongs to just one face if and only if it belongs to just one cell or lies in the interior of a diagonal. In particular, [no vertex of a valid subdivision](Proof/WeldInterior.lean) is interior to a face.

The policy `original` tests equality of the folded positions. Two copies of the same cut point may therefore separate and meet again. Setting [the strictness flag](Blooming/CoordStrictMotion.lean) to `true` adds the positive-time condition to either policy. At time zero the two sides of every cut still coincide. The immediate separation rule is stronger than the [no-recontact rule for sequential motions](https://github.com/viglietta/sequential-blooming/blob/proof/MODEL.md#2-permitted-moves-and-contact), which allows initial contacts to persist.

For each of the two reductions, all the contact rules give the same answer on every output. We make no such assertion about arbitrary nets.

## The decision problem

The input is a binary word. The verifiers [with](Proof/WeldValid.lean) and [without](Proof/GateVerification.lean) subdivisions reject a malformed word or a pair of drawings failing any condition of the selected variant. On valid input the question is whether a blooming exists under the chosen contact rule. A motion is never supplied as part of the input.

[Research announcement](README.md) · [Verification and source guide](VERIFY.md)
