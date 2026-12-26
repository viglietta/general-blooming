import StripTopologyCorner

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell
open SaddleMount.EffectivePlane (Plane lift residual det meet offset)
open Real
namespace Pattern.Coating
variable {P : Pattern J} {k : ℕ} (H : P.Coating k) {μ η δ : ℝ}

def shifted (i : Tile J) (z : ℚ) := offset (H.base i) (-(z*rimDepth k))

def adjacent (i : Tile J) (e : Fin (sideCount J i)) (z : ℚ) :=
  match linked J i e.val with
  | none => H.plane i e
  | some j => H.shifted (if j = i then parent J j else j) z

def sample (i : Tile J) (e f : Fin (sideCount J i)) (z : ℚ) :=
  meet (H.shifted i z) (H.adjacent i e z) (H.adjacent i f z)

variable (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))

include wd dp in
theorem boundary (i : Tile J) (e : (P.assembly.surface i).Edge)
    (z : ℚ) (p : SaddlePolygon.Point) :
    (P.assembly.blueprint.K μ i e).slack p.1 p.2 z = 0 ↔
      residual (H.adjacent i (P.index i e) z) ((P.frame i).f (placed (depth μ) (p.1,p.2,z))) = 0 := by
  unfold adjacent
  cases q : linked J i (P.index i e).val with
  | none => exact H.on_plane wd dp i e q (p.1,p.2,z)
  | some j =>
    obtain ⟨r,s⟩ := linked_iff.mp q
    have g := (incidence J j r).1
    rcases s with ⟨rfl,t⟩|⟨rfl,t⟩
    · have nd : j ≠ parent J j := by
        intro v
        have a := P.assembly.blueprint.path_eq (parent J j) j g
        have e' := congrArg List.length a
        rw [List.length_cons,←v] at e'
        omega
      simp only [ite_eq_right nd]
      have a : (P.assembly.pair _ _ g).i = e :=
        (P.index _).injective (Fin.ext ((P.assembly.parentSide _ _ g).trans t))
      subst e
      exact Seam.hinge_plane (B:=P.assembly.blueprint) (P.assembly.blueprint.pHinge _ _ g)
        (Seam.on_parent (P.assembly.pair _ _ g) (H.frame _) (H.unit _)) dp p z
    simp only
    have a : (P.assembly.pair _ _ g).j = e :=
      (P.index _).injective (Fin.ext ((P.assembly.childSide _ _ g).trans t))
    subst e
    exact Seam.hinge_plane (B:=P.assembly.blueprint) (P.assembly.blueprint.cHinge _ _ g)
      (Seam.on_child (P.assembly.pair _ _ g) (H.frame _) (H.unit _)) dp p z

include wd dp in
theorem vertex (g : P.assembly.blueprint.Good μ η δ)
    (i : Tile J) (e : (P.assembly.surface i).Edge) (b : Bool) (z : ℚ) :
    let l := P.index i e
    let r := P.index i ((P.assembly.surface i).angle e b)
    det (H.shifted i z) (H.adjacent i l z) (H.adjacent i r z) ≠ 0 ∧
      lift (H.sample i l r z) = EndShift.world (g.plate i).E (g.vertex i e b) (depth μ) z := by
  intro l r
  let V := g.vertex i e b
  have n := abs_pos.mp (g.small.1.trans_le V.angle)
  obtain ⟨a,d⟩ := Side.corner n V.first V.second (z:ℝ)
  exact Seam.corner_point n a d (H.frame i) (H.unit i) dp
    (H.boundary wd dp i e z) (H.boundary wd dp i ((P.assembly.surface i).angle e b) z)

include wd dp in
theorem front (g : P.assembly.blueprint.Good μ η δ)
    (i : Tile J) (e : (P.assembly.surface i).Edge) (b : Bool) :
    lift (H.sample i (P.index i e) (P.index i ((P.assembly.surface i).angle e b)) 0) =
      (P.assembly.surface i).corner e b := by
  have h := (H.vertex wd dp g i e b 0).2
  rw [Rat.cast_zero] at h
  exact h.trans (g.vertex_world i e b)

theorem cycle_at {n : ℕ} (C : Cycle n) (F : Placement) (e : (C.original F).Edge) :
    C.addr F ((C.original F).angle e C.rev) = back (C.addr F e) ∧
      (C.original F).corner e C.rev = C.spatial F (C.addr F e) := by
  have a := C.corners F e
  have b := C.ending F (e-1)
  rw [sub_add_cancel,←C.starting] at b
  have c := (C.ending F e).trans (C.starting F (e+1)).symm
  change C.addr F ((C.original F).angle e C.rev) = back (C.addr F e) ∧
    (C.original F).corner e C.rev = C.spatial F (C.addr F e)
  cases h : C.rev
  · rw [h] at a b
    change step (C.addr F (e-1)) = C.addr F e at b
    exact ⟨(back_step _).symm.trans (congrArg back b),a.1⟩
  rw [h] at a c
  change C.addr F e = step (C.addr F (e+1)) at c
  exact ⟨(back_step _).symm.trans (congrArg back c.symm),a.2⟩

theorem index_at (i : Tile J) (e : (P.assembly.surface i).Edge) :
    P.index i ((P.assembly.surface i).angle e (P.rim i).rev) = back (P.index i e) ∧
    (P.assembly.surface i).corner e (P.rim i).rev =
      (P.rim i).spatial (P.frame i) (P.index i e) :=
  cycle_at (P.rim i) (P.frame i) e

def pointAt (i : Tile J) (v : Fin (sideCount J i)) (z : ℚ) := H.sample i v (back v) z

include wd dp in
theorem read (g : P.assembly.blueprint.Good μ η δ) (i : Tile J)
    (v : Fin (sideCount J i)) (z : ℚ) :
    det (H.shifted i z) (H.adjacent i v z) (H.adjacent i (back v) z) ≠ 0 ∧
      lift (H.pointAt i v z) = EndShift.world (g.plate i).E
        (g.vertex i ((P.index i).symm v) (P.rim i).rev) (depth μ) z := by
  have t := H.vertex wd dp g i ((P.index i).symm v) (P.rim i).rev z
  dsimp only at t
  rw [(index_at i _).1,Equiv.apply_symm_apply] at t
  exact t

include wd dp in
theorem read_front (g : P.assembly.blueprint.Good μ η δ) (i : Tile J)
    (v : Fin (sideCount J i)) :
    lift (H.pointAt i v 0) = (P.rim i).spatial (P.frame i) v := by
  have t := H.front wd dp g i ((P.index i).symm v) (P.rim i).rev
  rw [(index_at i _).1,(index_at i _).2,Equiv.apply_symm_apply] at t
  exact t

#print axioms read
#print axioms read_front
#print axioms boundary
#print axioms vertex
#print axioms front
end Pattern.Coating
end PairedInteger.Strip.Topology
end
