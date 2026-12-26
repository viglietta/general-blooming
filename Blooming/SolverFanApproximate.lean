import SolverFanRotationError

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open FreeNet.Distributed.Twelve.Hinge (Rigid Z)
open FreeNet.Distributed.Twelve.Hinge.General (Direction localMotion localMotion_cont describes)
open Error (Close slope allowance)

def mark (d : V) (x : ℝ) := x * Real.sqrt (SaddleKin.sq d)

theorem close_map_iff {f : Point → Point} (k : FreeNet.Distributed.Twelve.Hinge.Rigid f) {p q : Point} {ε : ℝ} :
    Close (f p-f q) ε ↔ Close (p-q) ε := by
  have h : Error.norm2 (f p-f q) = Error.norm2 (p-q) :=
    (Book.Spine.square _ _).trans ((k p q).trans (Book.Spine.square _ _).symm)
  exact ⟨fun a => ⟨a.nonneg,h.symm.le.trans a.bound⟩,
    fun a => ⟨a.nonneg,h.le.trans a.bound⟩⟩

section Local
variable {U : Type} [TopologicalSpace U] (L : Direction)
    (A B : FreeNet.Distributed.Twelve.Hinge.Placement U)

theorem local_rigid (x : U) : FreeNet.Distributed.Twelve.Hinge.Rigid (localMotion L A B x) := by
  intro p q
  rw [localMotion,localMotion,L.frame.rigid,
    FreeNet.Distributed.Twelve.Hinge.rigid_inv (A.rigid x),B.rigid,
    FreeNet.Distributed.Twelve.Hinge.rigid_inv (show FreeNet.Distributed.Twelve.Hinge.Rigid L.frame.basis from L.frame.rigid)]

theorem local_gap (x : U) (q p : Point) (ε : ℝ) :
    Close (localMotion L A B x (L.frame.basis q) - L.frame.basis p) ε ↔
    Close (B.f x q - A.f x p) ε := by
  rw [localMotion,L.frame.basis.symm_apply_apply,close_map_iff L.frame.rigid,
    ← close_map_iff (A.rigid x),(A.f x).apply_symm_apply]

theorem local_size {p : Point} {R : ℝ} (h : Close (p-coords L.o) R) :
    Close (L.frame.basis p) R := by
  have e : L.frame.basis (coords L.o) = 0 := by
    change L.frame.basis (coords L.o) = (0,0,0)
    simpa [Direction.line,SaddleKin.add,SaddleKin.sm,coords,Z] using L.on_axis 0
  have w := (close_map_iff L.frame.rigid).mpr h
  rw [e,sub_zero] at w
  exact w

theorem local_pin {t ε : ℝ} (x : U)
    (h : Close (B.f x (L.line t)-A.f x (L.line t)) ε) :
    Close (localMotion L A B x (Z (mark L.d t)) - Z (mark L.d t)) ε := by
  rw [mark,← L.on_axis]
  exact (local_gap L A B x _ _ ε).mpr h

theorem initial_action {y : U} {z : Spin} (h : describes L A B y z) (p : Point) :
    localMotion L A B y p = FreeNet.circleMap L.d z p := by
  rw [localMotion,h,(A.f y).symm_apply_apply,L.acts,L.frame.basis.apply_symm_apply]

end Local

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    {E F : U → Placement} {d o : V} {t u ε : ℝ} {s : U} {z : Spin}

theorem approximate (ce : ContinuousAtPoints E) (cf : ContinuousAtPoints F)
    (p : 0 < SaddleKin.sq d) (h : t ≠ u)
    (small : slope (mark d t) (mark d u) ε ≤ 1/4)
    (a : ∀ x, Close ((F x).f (line d o t) - (E x).f (line d o t)) ε)
    (b : ∀ x, Close ((F x).f (line d o u) - (E x).f (line d o u)) ε)
    (valid : FreeNet.Spin.valid d z)
    (origin : ∀ q : V, (F s).f (coords q) = (E s).f (coords (turnAt d z o q))) :
    ∃ f : U → Spin, Continuous f ∧ f s = z ∧
      ∀ x, FreeNet.Spin.valid d (f x) ∧ ∀ q : V, ∀ R, Close (coords q - coords o) R →
        Close ((F x).f (coords q) - (E x).f (coords (turnAt d (f x) o q)))
          (allowance (mark d t) (mark d u) ε R) := by
  obtain ⟨n,nz,perp⟩ := FreeNet.Distributed.Twelve.Hinge.General.perpendicular d
  let L : Direction := ⟨o,d,n,p,nz,perp⟩
  let A := motion E ce
  let B := motion F cf
  have ne : mark d t ≠ mark d u := (mul_left_injective₀ (Real.sqrt_pos.mpr p).ne').ne h
  have ini : describes L A B s z := fun q => origin (SaddleKin.Frame.xyz q)
  obtain ⟨f,c,w,g⟩ := Error.measure (localMotion L A B) (localMotion_cont L A B)
    (local_rigid L A B) p ne small (fun x => local_pin L A B (t := t) x (a x))
    (fun x => local_pin L A B (t := u) x (b x)) valid (initial_action L A B ini)
  refine ⟨f,c,w,fun x => ⟨(g x).1,?_⟩⟩
  intro q R bound
  apply (local_gap L A B x (coords q) (L.act (f x) (coords q)) _).mp
  rw [L.acts]
  exact (g x).2 _ R (local_size L bound)

#print axioms approximate
end TriangleTree.Blade.Joint
