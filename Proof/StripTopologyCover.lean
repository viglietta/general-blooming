import StripTopologyVariable

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell
open SaddleMount.EffectivePlane (Plane lift residual det cross)
open SaddleMount.Strip (world Weld radius radius_sq tangent invert fresh shift parameter)
open SaddleMount.ExplicitNormal (dot positive distSq)
open Real
theorem shifted_slack {ι : Type} (B : Blueprint ι) (μ : ℝ) (i : ι) (e : (B.panel i).Edge)
    (x y r : ℝ) : (B.K μ i e).slack x y r =
      ((B.panel i).side e).slack x y 0 + r * B.value μ i e := by
  have z : (B.K μ i e).slack x y 0 = ((B.panel i).side e).slack x y 0 :=
    congrArg Prod.fst (B.basis μ i e (x,y,r))
  rw [←z,←B.eval μ i e]
  unfold SaddleShell.Side.slack
  ring

namespace Pattern

theorem det_radius {a b c : Plane} (h : det a b c ≠ 0) :
    c.1 ≠ b.1 ∧ 0 < radius b c := by
  have e : c.1 ≠ b.1 := by
    intro f
    apply h
    rw [det,f]
    simp [cross,dot]
    ring
  have v : 0 < distSq c.1 b.1 := positive (sub_ne_zero.mpr e)
  have z : det a b (tangent b c) = (distSq c.1 b.1)⁻¹ * det a b c := by
    simp [det,tangent,invert,cross,dot]
    ring
  have u : (tangent b c).1 ≠ 0 := by
    intro f
    apply mul_ne_zero (inv_ne_zero v.ne') h
    rw [←z,det,f]
    simp [dot,cross]
  have q : (0:ℝ) < radius b c^2 := by rw [radius_sq];exact_mod_cast positive u
  exact ⟨e,lt_of_le_of_ne (sqrt_nonneg _) (fun f => q.ne (by rw [←f];norm_num))⟩

variable (P : Pattern J)
structure Coating (k : ℕ) where
  base : Tile J → Plane
  unit : ∀ i, dot (base i).1 (base i).1 = 1
  frame : ∀ i, (P.frame i).f = world (base i)
  plane : ∀ i, Fin (sideCount J i) → Plane
  supports : ∀ i (k : Fin (sideCount J i)), Free J i k.val → (P.rim i).Supported (P.frame i) k (plane i k)
  seed : ∀ i (v : Fin (sideCount J i)), Free J i v.val →
    (∀ j, ∀ h : (build J).link j i, ¬Touch (inner J j i h) v) →
    ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 (base i).1 = 0 ∧
      plane i v = fresh (parameter k) (base i) n
  crossing : ∀ i j, ∀ h : (build J).link i j, ∀ k l,
    Touch (outer J i j h) k → Touch (inner J i j h) l →
    ∀ X, (P.rim i).EndAt (P.frame i) (outer J i j h) X →
    (P.rim i).EndAt (P.frame i) k X →
    (P.rim j).EndAt (P.frame j) (inner J i j h) X →
    (P.rim j).EndAt (P.frame j) l X →
    Weld (base i) (base j) (plane i k) (plane j l)

namespace Coating
variable {P} {k : ℕ} (H : P.Coating k)

def cut (i : Tile J) (e : (P.assembly.surface i).Edge) := H.plane i (P.index i e)
def distance (i : Tile J) (e : (P.assembly.surface i).Edge) :=
  shift (H.base i) (H.cut i e) (rimDepth k)

theorem weld (i j : Tile J) (h : (build J).link i j) (b : Bool) :
    let F := P.assembly.pair i j h
    Weld (H.base i) (H.base j) (H.cut i (F.near b)) (H.cut j (F.far b)) := by
    let F := P.assembly.pair i j h
    have p : P.index i F.i = outer J i j h := parentEdge i j h
    have q : P.index j F.j = inner J i j h := childEdge i j h
    refine H.crossing i j h (P.index i (F.near b)) (P.index j (F.far b)) ?_ ?_
      ((P.assembly.surface i).corner F.i b) ?_ ?_ ?_ ?_
    · rw [←p]
      exact (P.assembly.cyclic i).touch F.i b
    · rw [←q]
      exact (P.assembly.cyclic j).touch F.j (F.ends b)
    · rw [←p]
      exact (P.rim i).end_at (P.frame i) F.i b
    · exact (P.rim i).neighbor_at (P.frame i) F.i b
    · rw [←q,F.matching]
      exact (P.rim j).end_at (P.frame j) F.j (F.ends b)
    rw [F.matching]
    exact (P.rim j).neighbor_at (P.frame j) F.j (F.ends b)

theorem initial (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) (g : ¬ ∃ j, P.assembly.blueprint.inherits i e j) :
    BentRim (H.base i) (H.cut i e) (rimDepth k) (rimWidth k) ∧ H.distance i e = rimWidth k := by
  have x : ∀ j, ∀ h : (build J).link j i, ¬Touch (inner J j i h) (P.index i e) := by
    intro j h x
    rw [←childEdge (P:=P)] at x
    obtain ⟨u,r⟩ := (P.assembly.cyclic i).hits x
    let F := P.assembly.pair j i h
    refine g ⟨j,h,F.ends.symm u,?_⟩
    change (P.assembly.surface i).angle F.j (F.ends (F.ends.symm u)) = _
    rw [Equiv.apply_symm_apply]
    exact r
  obtain ⟨n,hn,hp,q⟩ := H.seed i _ (freeEdge i e f) x
  unfold distance cut
  rw [q]
  exact BentRim.first_edge k (H.unit i) hn hp

theorem regular (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) :
    dot (H.cut i e).1 (H.cut i e).1 = 1 ∧ (H.cut i e).1 ≠ (H.base i).1 ∧
      0 < radius (H.base i) (H.cut i e) := by
  by_cases g : ∃ j, P.assembly.blueprint.inherits i e j
  · obtain ⟨j,h,b,rfl⟩ := g
    have w := H.weld j i h b
    exact ⟨w.outgoing,det_radius w.second⟩
  have q := (H.initial i e f g).1
  exact ⟨q.unit,q.different,q.positive⟩

theorem supported (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) :
    Seam.Supports (P.assembly.surface i) e (H.base i) (H.cut i e) :=
  (P.rim i).supports (P.frame i) (H.frame i) e (H.supports i _ (freeEdge i e f))

theorem rim (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) :
    Seam.Rim (P.assembly.surface i) e (H.base i) (H.cut i e) (rimDepth k) (H.distance i e) :=
  let p := H.regular i e f
  Seam.supports_rim (H.supported i e f) _ (H.unit i) p.1 p.2.1 p.2.2

theorem transmission (i j : Tile J) (h : (build J).link i j) (b : Bool) :
    let F := P.assembly.pair i j h
    H.distance j (F.far b) = (F.transmit b).send
      (inset (P.joint j).start (rimDepth k) (rimDepth k)) (H.distance i (F.near b)) := by
  obtain ⟨_,q,t⟩ := Seam.seam_from_planes (P.assembly.pair i j h) b (H.frame i) (H.frame j)
    (H.weld i j h b) (rimDepth k)
    (H.rim i _ (P.assembly.blueprint.pFree i j h b)) (H.rim j _ (P.assembly.blueprint.cFree i j h b))
  exact Seam.transferred (P.assembly.pair i j h) b q t

variable {μ : ℝ} (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))

include wd dp in
theorem value (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) :
    P.assembly.blueprint.value μ i e = H.distance i e := by
  by_cases g : ∃ j, P.assembly.blueprint.inherits i e j
  · obtain ⟨j,h,b,rfl⟩ := g
    have t := value j _ (P.assembly.blueprint.pFree j i h b)
    rw [P.assembly.blueprint.propagate,t,dp]
    exact (H.transmission j i h b).symm
  have x : P.assembly.blueprint.offsets.source ⟨i,e⟩ = none :=
    dite_eq_right g
  unfold Blueprint.value
  rw [f,P.assembly.blueprint.offsets.unprescribed x,wd]
  exact (H.initial i e f g).2.symm
termination_by (P.assembly.blueprint.path i).length
decreasing_by rw [P.assembly.blueprint.path_eq _ _ h,List.length_cons]; exact Nat.lt_succ_self _

include wd dp in
theorem side (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) (x y r : ℝ) :
    (P.assembly.blueprint.K μ i e).slack x y r =
      ((P.assembly.surface i).side e).slack x y 0 + r * H.distance i e := by
  rw [←H.value wd dp i e f]
  exact shifted_slack P.assembly.blueprint μ i e x y r

include wd dp in
theorem on_plane (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) (x : Point) :
    (P.assembly.blueprint.K μ i e).slack x.1 x.2.1 x.2.2 = 0 ↔
      residual (H.cut i e) ((P.frame i).f (placed (depth μ) x)) = 0 := by
  rw [H.side wd dp i e f,H.frame,dp]
  exact H.rim i e f _ _ _

include wd dp in
theorem inside (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) (x : Point) :
    0 ≤ (P.assembly.blueprint.K μ i e).slack x.1 x.2.1 x.2.2 ↔
      residual (H.cut i e) ((P.frame i).f (placed (depth μ) x)) ≤ 0 := by
  obtain ⟨u,a,b⟩ := H.regular i e f
  let L := SaddleMount.Strip.side (rimDepth k) (H.unit i) u a b
  have q : Seam.Exact (P.assembly.surface i) e L :=
    Seam.supports_exact (H.supported i e f) _ (H.unit i) u a b
  rw [H.side wd dp i e f,H.frame,dp,q.unique]
  rw [show L.slack x.1 x.2.1 0+x.2.2*H.distance i e=L.slack x.1 x.2.1 x.2.2 by
    change L.slack x.1 x.2.1 0+x.2.2*L.shift = _
    unfold SaddleShell.Side.slack;ring]
  exact SaddleMount.Strip.side_inside _ x _ _ _ _

#print axioms value
#print axioms inside
#print axioms on_plane
end Coating
end Pattern
end PairedInteger.Strip.Topology
end
