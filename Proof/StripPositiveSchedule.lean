import StripPositiveAngles
import DividerSpineShallow
import DividerPoseSafeAngle

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}

def homeAt (I : SingleCut.Instance n) (r : ℝ) := Front.dial r (home I)

structure Script (Z : Scheme I) (S : Scale I r D) where
  q : ℝ → Blade I → ℝ
  cont : Continuous q
  start : q 0 = homeAt I r
  finish : q 1 = Front.finish Z S

theorem scripted (Z : Scheme I) (S : Scale I r D) (yes : I.canReverse) :
    ∃ A : Script Z S, ∀ u ∈ UnitRange, Front.Stage Z S (A.q u) := by
  obtain ⟨γ,h⟩ := Front.path Z S yes
  let f := fun t : ℝ => Scheme.Route.early (t/2)
  have c : Continuous f := Scheme.Route.early_cont.comp (by fun_prop : Continuous (fun t : ℝ => t/2))
  have x : f 0 = 0 := by apply Subtype.ext; norm_num [f,Scheme.Route.early]
  have y : f 1 = 1 := by apply Subtype.ext; norm_num [f,Scheme.Route.early]
  exact ⟨⟨γ ∘ f,γ.continuous.comp c,(congrArg γ x).trans γ.source,
    (congrArg γ y).trans γ.target⟩,fun u _ => h (f u)⟩

def direct (Z : Scheme I) (S : Scale I r D) : Script Z S where
  q u := (1-u) • homeAt I r + u • Front.finish Z S
  cont := by fun_prop
  start := by simp
  finish := by simp

structure DockBasis where
  basis : Point ≃ₜ Point
  rigid : ∀ P Q, sqDist (basis P) (basis Q) = sqDist P Q

def DockBasis.ofFrame (F : Frame) : DockBasis := ⟨F.basis,F.rigid⟩

structure Setup (Z : Scheme I) (S : Scale I r D) (ε M : ℝ) where
  raw : Tile I → Frame
  chart : DockBasis
  rootFirst : ∀ P, (chart.basis P).1 = ((raw (Scheme.root I)).basis P).1
  base : Tile I → ℝ
  valid : ∀ i, Initial (base i)
  low : ∀ p, 2*π/3 ≤ base (.inl p)
  high : ∀ b, base (.inr b) ≤ 5*π/9
  small : ∀ p, π - base (.inl p) ≤ ε
  offsets : ∀ b, |base (.inr b) - Z.angle S 0 (homeAt I r) (.inr b)| ≤ ε
  anchors : ∀ b, sep (raw (.inr b)).origin (Z.frame S (.inr b)).origin ≤ ε
  axes : ∀ b, sep (raw (.inr b)).z (Z.frame S (.inr b)).z ≤ ε
  supportSize : ∀ p, len (raw (.inl p)).origin ≤ M
  bladeSize : ∀ b, len (Z.frame S (.inr b)).origin ≤ M
  dockSize : len S.dock.origin ≤ M
  dockPoint : sep (raw (Scheme.root I)).origin S.dock.origin ≤ ε
  dockNormal : sep (raw (Scheme.root I)).x S.dock.x ≤ ε

namespace Setup
variable (B : Setup Z S ε M) (A : Script Z S)

def F : Tile I → DockBasis
  | .inl none => B.chart
  | .inl (some i) => .ofFrame (B.raw (.inl (some i)))
  | .inr b => .ofFrame (B.raw (.inr b))

theorem child {j : Tile I} (h : j ≠ Scheme.root I) : (B.F j).basis = (B.raw j).basis := by
  rcases j with (_|p)|b
  · exact (h rfl).elim
  · rfl
  rfl

include B in
theorem positive : 0 < ε :=
  (sub_pos.mpr (B.valid (Scheme.root I)).2).trans_le (B.small none)

include B in
theorem room : 0 ≤ M := (nonneg _).trans B.dockSize

def get : Tile I → Joint
  | .inl p => support (B.raw (.inl p)) (B.valid (.inl p))
  | .inr b => blade (B.raw (.inr b))
    (Z.cont_angle S (σ:=fun _ => 0) continuous_const A.cont (.inr b))
    (by rw [A.finish]; exact Z.end_angle S _) (B.valid (.inr b))

theorem frame (i : Tile I) : (B.get A i).frame = (B.raw i).basis := by cases i <;> rfl
theorem initial (i : Tile I) : (B.get A i).start = B.base i := by cases i <;> rfl

theorem active (h : u ∈ UnitRange) (i : Tile I) :
    Active (B.get A i).start ((B.get A i).angle u) := by
  rcases i with p|b
  · have t := B.valid (.inl p)
    have z := support_range (B.raw (.inl p)) t h
    exact ⟨t,⟨t.1.trans z.1,z.2⟩,.inr ((B.low p).trans z.1)⟩
  exact ⟨B.valid (.inr b),clamp_range _,.inl (B.high b)⟩

theorem increment (h : u ∈ UnitRange) (p : DividerTree.Support (groups I)) :
    |(B.get A (.inl p)).angle u - (B.get A (.inl p)).start| ≤ ε := by
  have e := support_range (B.raw (.inl p)) (B.valid (.inl p)) h
  change (B.get A (.inl p)).angle u ∈ Set.Icc (B.base (.inl p)) π at e
  rw [B.initial,abs_of_nonneg (sub_nonneg.mpr e.1)]
  exact (sub_le_sub_right e.2 _).trans (B.small p)

def walk := Z.walk ([] : List Joint) (fun i l => B.get A i :: l)

theorem root : B.walk A (Scheme.root I) = [] := Z.walk_root _ _

theorem step {i j : Tile I} (e : Z.link i j) :
    B.walk A j = B.get A j :: B.walk A i := Z.walk_edge _ _ e

theorem supports (p : DividerTree.Support (groups I)) :
    (B.walk A (.inl p)).length = Z.grade (.inl p) ∧
    ∀ k ∈ B.walk A (.inl p), ∃ y, k = B.get A (.inl y) := by
  cases p with
  | none =>
    change (B.walk A (Scheme.root I)).length = _ ∧ ∀ k ∈ B.walk A (Scheme.root I), _
    rw [B.root]
    exact ⟨rfl,by simp⟩
  | some g =>
    obtain ⟨s,i⟩ := g
    let w := DividerSpine.before s i
    have e : Z.link (.inl w) (.inl (some (s,i))) := ⟨s,i,rfl,rfl⟩
    have r := supports w
    rw [B.step A e,List.length_cons,r.1,Z.rank e]
    constructor
    · rfl
    intro k hk
    rcases List.mem_cons.mp hk with a|a
    · exact ⟨_,a⟩
    exact r.2 k a
termination_by DividerTree.supportDepth p
decreasing_by exact (Z.rank e).le

theorem shallow (h : u ∈ UnitRange) (s : ε ≤ 1) (a : 60*((groups I:ℝ)+1)*ε ≤ 1)
    {i j : Tile I} (e : Z.link i j) : Shallow (B.walk A i) u := by
  rcases i with p|b
  · obtain ⟨hl,v⟩ := B.supports A p
    refine ⟨ε,⟨B.positive.le,s⟩,?_,?_⟩
    · rw [hl]
      have b : (Z.grade (.inl p) : ℝ) ≤ (groups I:ℝ) + 1 := by exact_mod_cast Z.depth_bound _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) B.positive.le).trans a
    intro J k
    obtain ⟨y,rfl⟩ := v J k
    exact B.increment A h y
  exact False.elim e

#print axioms scripted
#print axioms active
#print axioms shallow
end Setup
end SaddleMount.Strip.Positive
end
