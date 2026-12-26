# Two nets on ten vertices that admit no blooming

**Giovanni Viglietta** · [Exact coordinates and cuts](Coordinates.md)

**Theorem.** There is a polyhedron of genus zero with 10 triangles and 3 strictly convex quadrilaterals having a net that admits no blooming. There is also such a polyhedron with 16 triangular faces. Each polyhedron has 10 vertices, no two faces are coplanar, and the vertices of both the polyhedron and the net can be given integer coordinates.

A *blooming* takes the cut surface continuously from the polyhedron to the prescribed net. The faces remain rigid, the uncut edges remain joined and the relative interiors of distinct faces remain disjoint. We allow simultaneous rotations, reversals and any contact involving a boundary point.

We prove a little more. In each example we can specify three faces such that, in any continuous motion taking the faces into a common plane and keeping the hinges joined, two of the three must meet in their relative interiors.

## The strip

The [coordinate tables](Coordinates.md) specify the two polyhedra, their nets and the finite arithmetic tests verifying both drawings. We use the rational coordinates before the final dilation. Write $v_i$ for vertex $i$ and use the third coordinate for height.

In the triangular example, seven consecutive faces of the net form the following strip. Each triple lists the indices of the vertices of a triangle, and successive triangles are hinged along their common side.

~~~text
018    178    278    237    367    467    456
~~~

In the other example, $178$ and $278$ form a single quadrilateral, as do $367$ and $467$. The strip then has only five faces. We may still consider the seven triangles, with two of the hinges held flat. The rest of the surface can be discarded for the motion argument.

The three faces of interest are the end triangles $018,456$ and the middle triangle $237$. Fix the middle triangle by a continuous change of frame. Its bottom vertex $O=v_7$ is nearly 100,000 units below its other two vertices. Thus the sides from $O$ act as two nearly parallel hinges. Each end triangle is attached along a short hinge that stays nearly vertical, even when all six hinges turn.

We shall follow the relative order of four points at height $-1$, two on the middle triangle and one in each end triangle. The order is measured perpendicular to the horizontal line joining the two short hinges at height zero. If all faces become coplanar, the two marks on the middle triangle must be at the same level in this order. We show that this cannot happen.

## Two horizontal sections

Use the following notation on the two sides of the strip. Each side consists of triangles $OPU,OBU,BUL$. The mark names in the last three columns will be used to distinguish the two sides.

| Side | $P$ | $U$ | $B$ | $L$ | On $OP$ | On $BU$ | Inside $BUL$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Left | $v_2$ | $v_8$ | $v_1$ | $v_0$ | $R$ | $X$ | $A$ |
| Right | $v_3$ | $v_6$ | $v_4$ | $v_5$ | $S$ | $Y$ | $E$ |

Let $R,S$ be the points of height $-1$ on the two sides $OP$ of the middle triangle. Let $X,Y$ be the points of height zero on the short hinges $BU$. Draw the segments from $X,Y$ to the respective tips $L$ and take $A,E$ at height $-1$ on these segments. These last four marks may move within their faces.

Write $|IJ|$ for the length of the **horizontal projection** of $IJ$ and $\|IJ\|$ for its spatial length. Throughout the motion the marks are well defined, vary continuously and satisfy

$$
 |RS|>1.99,\qquad
 0.70<|XR|,|YS|<0.84,\qquad
 |XA|,|YE|<0.46.
$$

To verify these estimates, let $h$ be the upward unit vector. On either side write $M$ for the corresponding point $R$ or $S$. Direct substitution in the [coordinate formulas](Coordinates.md) gives the following initial bounds for both examples. Write $z$ for height.

$$
\begin{aligned}
& |RS|>1.99,\qquad \|MU\|<1.4,\qquad 0.706<|MU|<0.826,\\
& \|BU\|<0.0041,\qquad 0.00199<z(U),-z(B)<0.00201,\\
& z(L)<-1.0099,\qquad \|UL\|^2<1.231,\qquad |UL|<0.455.
\end{aligned}
$$

The initial ratios of horizontal length to upward increment for $OP,OU,BU$ are less than $1/40000,1/40000,2/40000$, respectively. Each ratio bounds the distance of the corresponding unit direction from $h$. The first direction is fixed. By rigidity of $OPU$ the second stays within $3/40000$ of $h$. The distance between the second and third unit directions is initially less than $3/40000$ and is constant by rigidity of $OBU$. Thus the third direction stays within $6/40000$ of $h$.

Indeed, a vector $w$ fixed in a triangle with a unit direction $d$ has constant $w\cdot d$ and constant $\|w\times d\|$. Replacing $d$ by $h$ changes either quantity by at most $\|w\|\,\|d-h\|$. Thus the changes in vertical component and in horizontal length are each bounded by $\|w\|$ times the sum of the initial and current errors in the unit direction.

Apply this observation to $MU,UB,UL$, using the directions of $OP,OU,BU$, respectively. The changes are less than $0.00007,0.000001,0.00025$, respectively. Hence $U$ stays above height zero, $B$ below zero and $L$ below $-1$. This proves the existence and continuity of the marks. In particular, $A,E$ are interior points. The bounds on $|XR|,|YS|$ follow from those on $|MU|$ and $\|BU\|$. Finally,

$$
 |XA|\le |XL|\le \|BU\|+|UL|<0.0041+0.455+0.00025<0.46,
$$

and the same holds for $|YE|$.

## The order of the four points

Work in horizontal projection. Take $X$ as origin and use a positively oriented orthonormal frame with positive $u$-axis pointing toward $Y$. Denote the other coordinate by $v$. Since

$$
 |RS|>|XR|+|YS|,
$$

$X$ and $Y$ are distinct and $u_R<u_S$. Indeed the vector from $R$ to $S$ differs from that from $X$ to $Y$ by less than its own length, so the two have positive scalar product.

Initially we have

$$
 v_R>v_E>v_A>v_S,\qquad u_A>u_R,\qquad u_E<u_S.
$$

Moreover, at their respective $v$-coordinates, $A$ lies strictly to the right of $RS$ and $E$ strictly to its left. These last two inequalities are

$$
\begin{aligned}
(v_R-v_S)(u_A-u_R)&>(u_S-u_R)(v_R-v_A),\\
(u_S-u_R)(v_R-v_E)&>(v_R-v_S)(u_E-u_R).
\end{aligned}
$$

All seven comparisons can be checked with rational numbers. Multiply both coordinates by $|XY|$, so that for a projected point $Z$ they are $(Y-X)\cdot(Z-X)$ and $\det(Y-X,Z-X)$. In the order displayed, the differences of the two sides of the seven inequalities, computed with these scaled coordinates and rounded to four decimal places, are the same for both examples.

$$
 0.0825,\quad 0.0145,\quad 0.1030,\quad
 0.5110,\quad 0.6005,\quad 0.0052,\quad 0.0026.
$$

Suppose that the three triangle interiors stay disjoint, and consider the first time any comparison becomes an equality. All seven weak inequalities still hold.

First, if $v_A=v_E$, then $u_A\le u_E$. Otherwise the segments $XA$ and $YE$ intersect in their relative interiors. Indeed, taking equal fractions along them gives equal heights and equal $v$-coordinates, while the order of the $u$-coordinates reverses. This would give an intersection in the interiors of the end triangles.

If $v_R=v_S$, all four levels agree. Then $u_R\le u_A\le u_E\le u_S$, so $A$ lies on $RS$. Since $|XA|<0.46$, whereas $|XR|>0.70$ and $|XS|\ge |RS|-|XR|>1.15$, the point $A$ lies in the open segment. This puts it in the interior of the middle triangle, a contradiction.

Consequently $v_R>v_S$. Neither of the last two inequalities can be tight, since that too puts an interior point of an end triangle on the open segment $RS$. The strict side inequalities now imply $u_A>u_R$, $u_E<u_S$ and exclude $v_A=v_E$.

If $v_R=v_E$, we obtain $u_E<u_R<u_A$. Since $u_E>|XY|-0.46$ and $u_A<0.46$, this gives $|u_R|<0.46$. Also $|v_R|=|v_E|<0.46$. Hence

$$
 |XR|<0.46\sqrt{2}<0.70,
$$

a contradiction. If $v_S=v_A$, then $u_E<u_S<u_A$, and the same argument with the origin at $Y$ gives $|YS|<0.70$. This exhausts all possible first equalities.

In a common plane the two horizontal sections through $X,Y$ and through $R,S$ would be parallel. We would have $v_R=v_S$, which we have just excluded. This proves the theorem.

