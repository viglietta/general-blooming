# Coordinates of the polyhedra and their nets

**Giovanni Viglietta** · [The two examples and the proof](README.md)

We give both drawings by rational formulas. The only parameter is $e$. Take $e=0$ for the polyhedron with 13 faces and $e=1$ for the one with 16 triangles. Clearing the denominators in the two drawings together gives integer vertex coordinates.

## Vertices and faces

Write $v_i$ for vertex $i$. In a list of vertices, $abc$ denotes the triangle with vertices $v_a,v_b,v_c$. We use the same numbering of the triangles in the two examples.

~~~text
 i    0    1    2    3    4    5    6    7
 Tᵢ  018  178  278  237  367  467  456  147

 i    8    9   10   11   12   13   14   15
 Tᵢ  145  156  016  068  368  389  239  289
~~~

For $e=0$ we join three pairs of triangles to make quadrilaterals. None of the three diagonals is an edge of this polyhedron.

| Triangles | Quadrilateral in cyclic order | Diagonal |
| --- | --- | --- |
| 1 and 2 | 1728 | 78 |
| 4 and 5 | 3746 | 76 |
| 12 and 13 | 8639 | 38 |

Retain the sides common to the following pairs of triangles and cut along all remaining edges. When $e=0$ the three pairs in the table are already joined within faces. When $e=1$ their common sides are hinges.

~~~text
(0,1)  (1,2)  (2,3)  (3,4)  (4,5)  (5,6)
(0,11) (11,10) (11,12) (12,13) (13,15) (13,14)
(6,9)  (9,8)  (8,7)
~~~

These pairs form a tree on the triangles. Contracting the three indicated edges of this tree gives the tree on the 13 faces.

## The folded polyhedron

To indicate the shape, we give the vertices to eight decimal places. The two sets of coordinates agree to this precision. Use the exact construction below for the incidence and separation tests.

~~~text
 i          x            y                 z
 0     1.02317444    0.00910719       -1.00991998
 1     0.70000001    0.09999992       -0.00199923
 2     0.00000000    0.00000000       -0.99900000
 3     2.00000000    0.00000000       -0.99900000
 4     1.19999999    0.19999991       -0.00200009
 5     0.79599878   -0.00705063       -1.01000241
 6     1.20000001    0.20000000        0.00199999
 7     1.00000000   -2.00000000   -99999.99999996
 8     0.69999999    0.10000000        0.00199999
 9    38.23333230  -16.63333317      -67.39866600
~~~

For both drawings to have integer coordinates after scaling, we arrange that every face plane has a rational unit normal. Write a plane $p$ as $n_p\cdot x=h_p$, where $\|n_p\|=1$. A plane label such as $728$ specifies three vertices on the plane. The order of the digits has no significance. Some planes are used only to construct vertices.

Let $m=10^{17}$. Read the table below from top to bottom, using three operations.

* **F** $p\ a\ b\ c$. Put $r=a/m$, $s=b/m$ and set

$$
n_p=\frac{(2r,2s,1-r^2-s^2)}{1+r^2+s^2}.
$$

  Use $h_p=c/m$ for a numerical entry $c$. An entry naming a vertex $v_i$ prescribes $h_p=n_p\cdot v_i$.

* **T** $p\ i\ j\ q\ k$. Turn plane $q$ about the line through $v_i,v_j$, both of which lie in $q$. With $d=(v_j-v_i)/\|v_j-v_i\|_\infty$ and $t=k/m$, put

$$
n_p=\frac{(1-t^2\|d\|^2)n_q+2t(d\times n_q)}{1+t^2\|d\|^2},
\qquad h_p=n_p\cdot v_i.
$$

  The denominator is the length of the numerator since $n_q\cdot d=0$. Thus the new plane has a rational unit normal. The norm with subscript $\infty$ is the largest absolute coordinate. All other norms are Euclidean.

* **V** $i\ p\ q\ r$. Take $v_i$ to be the intersection of the three planes $p,q,r$. All ten linear systems are nonsingular for both parameter values.

~~~text
F 237                   0   -99998000000020200       -1998019959820
F 239                   0   -78039531627389063   -24275206767998224
F 279  -39890405715771316   -91697701819446132       -1433649825005
F 379  -41715847944944421   -90880916976037129   -83435793076624289
V 2    237 239 279
V 3    237 239 379
V 7    237 279 379
V 9    239 279 379
T 728  7 2 237    7105272101629199
T 839  3 9 239   -9070852254705472
T 829  2 9 239    5622449191605597
T 376  3 7 237   12309217621896577
V 8    728 839 829
F 816   19611195455253304   -98055981198505652   v8
T 863  8 3 839   e
V 6    376 863 816
F 714   19611198133610362   -98055990668051809   v7
T 178  7 8 728   e
V 1    178 714 816
T 146  1 6 816   48077041616
T 476  7 6 376   e
V 4    146 714 476
T 018  1 8 816  -24022036103715102
T 016  1 6 816   -7358562806223448
T 068  6 8 816    7346675493451403
T 456  4 6 146   13896601050734546
T 145  1 4 146   -5997999086669478
T 156  1 6 146   -5994610744127623
V 0    018 016 068
V 5    456 145 156
~~~

Exactly three turns depend on $e$. When they are zero, planes $863,178,476$ coincide with $839,728,376$, respectively, giving the three quadrilaterals.

## The net

Root the tree of triangles at $T_3$. An affine reflection in the plane $w\cdot x=b$ is given by

$$
R(w,b)(x)=x-2\frac{w\cdot x-b}{w\cdot w}\,w.
$$

Map $T_3$ to $z=0$ by $A_3=R(n_{237}+(0,0,1),h_{237})$. Suppose $T_i$ has already been placed by $A_i$ and $T_j$ is its child. If the shared side is a diagonal of a quadrilateral put $A_j=A_i$. Otherwise let $p,q$ be the planes of $T_i,T_j$, respectively. Set

$$
A_j=A_i\circ R(n_p\pm n_q,h_p\pm h_q),
$$

using the same sign in both places. The two choices reflect the child plane onto the parent plane while fixing the common side. Choose the sign that sends the two opposite vertices to opposite sides of the line containing the common side. The planar coordinates on $T_j$ are the first two coordinates of $A_j(v_k)$ for its three vertices $k$.

All these maps have rational coefficients. Multiply every coordinate of the folded polyhedron and of the net by the least common multiple of the positive denominators of all the coordinates in lowest terms.

For a check on the development, the plus sign is used on the pairs $(0,1),(5,6),(0,11),(13,15),(6,9)$ and on the three additional hinges when $e=1$. All other hinges use the minus sign. The common multiplier has 101,440 binary digits for $e=0$ and 319,996 for $e=1$.

## Verification of the drawings

The following tests use the coordinates before clearing denominators. They require only rational arithmetic. To keep the numbers small in the strict inequalities one may enclose each coordinate $a$ between $b/10^{42}$ and $(b+1)/10^{42}$, where $b=\lfloor 10^{42}a\rfloor$, and use interval arithmetic. All exact incidences follow from the construction.

### The surface

The 16 triangles form an abstract sphere. Starting with the boundary of tetrahedron $3678$, insert vertices $2,1,0,4,5,9$ in triangles $378,678,168,167,146,238$, respectively. At each insertion replace the indicated triangle by the three triangles joining its sides to the new vertex. This describes only the incidences.

Write $[i,j,k,l]$ for the determinant of the three vectors $v_j-v_i,v_k-v_i,v_l-v_i$. The following counts are for $i<j<k<l$.

| Parameter | Positive | Zero | Negative |
| --- | ---: | ---: | ---: |
| 0 | 107 | 3 | 100 |
| 1 | 110 | 0 | 100 |

The three zeros are precisely the quadrilaterals. In each, the cross products of consecutive directed sides have positive dot product with the first of these cross products, and the two triangles lie on opposite sides of their shared diagonal. Thus the quadrilaterals are strictly convex. No two faces of either polyhedron are coplanar.

Keep the 16 triangles for the intersection test. For every edge $ij$ and every triangle $abc$ with no common vertex, form $[a,b,c,i][a,b,c,j]$.

| Parameter | Positive | Zero | Negative |
| --- | ---: | ---: | ---: |
| 0 | 101 | 17 | 60 |
| 1 | 108 | 0 | 70 |

A positive product puts both endpoints strictly on the same side. For a zero product the endpoint on the plane is the fourth vertex of a strictly convex quadrilateral, outside the triangle. In every negative case, the three determinants

$$
[i,j,a,b],\quad [i,j,b,c],\quad [i,j,c,a]
$$

include both signs. These numbers are proportional to the barycentric coordinates of the point where the line meets the plane, taken in cyclic order. Hence the edge misses the triangle.

These tests suffice. Two noncoplanar triangles sharing an edge can meet only along that edge. Any other improper intersection of noncoplanar triangles would give a point of one edge in the other triangle, away from any common vertex. An edge out of a common vertex can meet the plane again only if both endpoints lie in it. The four-vertex test then places the other endpoint at the fourth corner of a convex quadrilateral, and the edge must be a side of the quadrilateral since only one of its diagonals occurs in the triangulation. This proves that both spheres are embedded.

### The net

Identify two copies of a vertex precisely when the path between their triangles uses only retained sides containing that vertex. Count pairs of **faces** after merging the quadrilaterals for $e=0$.

| Parameter | No identified vertices | One identified vertex | Two identified vertices |
| --- | ---: | ---: | ---: |
| 0 | 53 | 13 | 12 |
| 1 | 75 | 30 | 15 |

The following tests succeed on every pair in the respective columns. All side tests in the plane are signs of two-by-two determinants.

1. Some side of one face has all vertices of the other strictly on the exterior side of its supporting line.
2. Let $p$ be the shared vertex. Form a list of vectors from $p$ to all the other vertices of the first face, and from all the other vertices of the second face to $p$. Some vector in the list has strictly positive determinant with every other vector. Rotating the line along this vector slightly clockwise puts all vectors strictly to its left. The parallel line through $p$ then strictly separates the remaining vertices.
3. The two identified vertices are the ends of a hinge. The remaining vertices are strictly on opposite sides of its line.

As a further check, the squared distances between vertices of each face agree in the two drawings, giving 48 equalities in either example. Thus the indicated cuts give nets with only the contacts forced by the hinges.

