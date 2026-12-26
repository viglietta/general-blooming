import DividerCircle
import DividerPoseSafeFlat
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Front
open SaddleKin SaddleMount.DividerPose
variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)

def spin (q : Blade I → ℝ) : Spins I :=
  fun i => Spin.dial ((rig Z S).dir i) 1 (q i)

theorem spinning : Continuous (spin Z S) :=
  continuous_pi fun i => (Spin.dial_cont _ _).comp (continuous_apply i)

theorem spin_valid (q : Blade I → ℝ) : (rig Z S).circle (spin Z S q) :=
  fun _ => Spin.valid_dial _ _ _

theorem spin_dial (p : Signals I) : spin Z S (dial r p) = (rig Z S).angles p := by
  funext i
  simp only [spin,Layout.angles,Spin.dial,one_mul]
  have h : dial r p i = (rig Z S).q * signal p i := by
    change dial r p i = r^27/2*_
    rcases i with l|k <;> simp only [dial,Sum.elim_inl,Sum.elim_inr,signal] <;> ring
  rw [h]

theorem path_zero {L : ℕ → Pivot} (z : ∀ j, (L j).sn = 0) (u : ∀ j, (L j).cs = 1)
    (m : ℕ) (P : V) : path L m P = P := by
  induction m generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [path,ih]
    ext <;> simp [Pivot.move,transform,add,sm,sub,z,u]

theorem orbit_spin (q : Blade I → ℝ) (i : Blade I) (x : Point) :
    orbit Z S (rest I) (spin Z S q) i x = Pose.xyz (put Z S q i x) := by
  rcases i with l|k
  · simp only [orbit,put,Sum.elim_inl]
    rw [path_zero (L := (rest I).L Z S)
      (by intro j; unfold Angles.L; split <;> rfl)
      (by intro j; unfold Angles.L; split <;> rfl)]
    unfold move rotate hinge
    rw [(soundL Z S l).base]
    simp only [Layout.rotL,spin,Spin.dial,one_mul]
    rfl
  · simp only [orbit,put,Sum.elim_inr]
    rw [path_zero (L := (rest I).R Z S)
      (by intro j; unfold Angles.R; split <;> rfl)
      (by intro j; unfold Angles.R; split <;> rfl)]
    unfold move rotate hinge
    rw [(soundR Z S k).base]
    simp only [Layout.rotR,spin,Spin.dial,one_mul]
    rfl

theorem landing (l : Row I) (y z : ℝ) : depth r
    ((rig Z S).rotL (spin Z S (finish Z S)) l y z) = 0 := by
  have h := (soundL Z S l).coplanar (y,z)
  unfold move rotate hinge at h
  rw [(soundL Z S l).base] at h
  simp only [Layout.rotL,spin,Spin.dial,one_mul]
  exact h

def Clear (a : Angles I) (b : Spins I) :=
  ∀ i j, i ≠ j → ∀ x ∈ blade Z S i, ∀ y ∈ blade Z S j,
    orbit Z S a b i x ≠ orbit Z S a b j y

def valid (strict : Bool) (a : Angles I) (b : Spins I) :=
  if strict then Clear Z S a b else (picture Z S a b).Safe

theorem safe_of_valid {strict a b} (h : valid Z S strict a b) :
    (picture Z S a b).Safe := by
  cases strict
  · exact h
  exact fun i j ne x hx y hy => (show Clear Z S a b from h) i j ne x
    (interior_subset hx) y (interior_subset hy)

def Reachable (strict : Bool) : Prop :=
  ∃ (A : unitInterval → Angles I) (b : unitInterval → Spins I),
    Continuous b ∧ (∀ t, (rig Z S).circle (b t)) ∧
    (∀ j < 2*groups I, Continuous fun x => (A x).sn j) ∧
    (∀ j < 2*groups I, Continuous fun x => (A x).cs j) ∧
    (∀ t, valid Z S strict (A t) (b t)) ∧
    b 0 = (rig Z S).angles (home I) ∧ A 0 = rest I ∧
    b 1 = spin Z S (finish Z S) ∧ A 1 = rest I

theorem only_if (hD : RoomFor I D) {strict} (h : Reachable Z S strict) : I.canReverse := by
  obtain ⟨a,b,hc,cir,sn,cs,good,bs,ac,bt,_⟩ := h
  apply full_circle Z S a b hD hc cir sn cs (fun x => safe_of_valid Z S (good x)) bs ac (t:=1)
  rw [bt]
  exact landing Z S _

theorem achievable {strict : Bool}
    (path : JoinedIn {q | Stage Z S q} (dial r (home I)) (finish Z S))
    (sep : ∀ q, Stage Z S q → ∀ i j, i ≠ j → ∀ x ∈ blade Z S i, ∀ y ∈ blade Z S j,
      put Z S q i x ≠ put Z S q j y) : Reachable Z S strict := by
  obtain ⟨p,hp⟩ := path
  refine ⟨fun _ => rest I,spin Z S ∘ p,(spinning Z S).comp p.continuous,
    fun _ => spin_valid Z S _,fun _ _ => continuous_const,fun _ _ => continuous_const,
    ?_,by rw [Function.comp_apply,p.source,spin_dial],rfl,by rw [Function.comp_apply,p.target],rfl⟩
  intro t
  have c : Clear Z S (rest I) (spin Z S (p t)) := by
    intro i j ne x hx y hy eq
    rw [orbit_spin,orbit_spin] at eq
    apply sep _ (hp t) i j ne x hx y hy
    exact (show Function.Injective Pose.xyz by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
      simpa [Pose.xyz] using h) eq
  cases strict
  · exact safe_of_valid Z S (strict:=true) (a:=rest I) (b:=spin Z S (p t)) c
  exact c

#print axioms only_if
#print axioms achievable
end Front
end FreeNet.Distributed.Twelve
