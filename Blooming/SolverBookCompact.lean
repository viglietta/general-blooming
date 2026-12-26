import SolverBookOpposite
import SolverBookRoute
import SolverBookSwing

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Filter Set Topology
open SaddleShell (Point sqDist)
open SaddleKin (point)
open FreeNet.Distributed.Twelve.Front (dial five)

variable {δ : ℝ} (w : |δ| ≤ 3) (lo : r^2 ≤ δ)

def material {m : ℕ} (C : Chart m) : Set Point := {p | C.contains (point p)}

theorem closed_material {m : ℕ} (C : Chart m) : IsCompact (material C) := by
  let T := {z : ℝ × ℝ | Closed ⟨z.1,z.2⟩}
  have h : IsCompact T := by
    have e : T = (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {z : ℝ × ℝ | z.1+z.2 ≤ 1} := by
      ext z
      change (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1) ↔
        (((0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1)) ∧ z.1+z.2 ≤ 1)
      constructor
      · rintro ⟨a,b,c⟩
        exact ⟨⟨⟨a,by linarith⟩,b,by linarith⟩,c⟩
      rintro ⟨⟨⟨a,_⟩,b,_⟩,c⟩
      exact ⟨a,b,c⟩
    rw [e]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  let f (j : Fin (m+1)) (z : ℝ × ℝ) := (C.chain.face j).atPoint ⟨z.1,z.2⟩
  have e : material C = ⋃ j, f j '' T := by
    ext p
    constructor
    · rintro ⟨j,x,t,b⟩
      exact mem_iUnion.mpr ⟨j,(x.a,x.b),t,(congrArg coords b).symm⟩
    intro u
    obtain ⟨j,z,l,rfl⟩ := mem_iUnion.mp u
    exact ⟨j,⟨z.1,z.2⟩,l,rfl⟩
  rw [e]
  refine isCompact_iUnion fun j => h.image ?_
  unfold f Face.atPoint
  fun_prop

theorem roll_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} {P : X → Point}
    (d : Side) (r : ℝ) (i : ℕ) (a : ℝ) (ht : Continuous t) (hp : Continuous P) :
    Continuous fun x => coords (roll d r i a (t x) (point (P x))) := by
  unfold roll
  generalize d.axis (r^10) a = B
  have nz (x : X) : 1 + SaddleKin.sq B * t x ^ 2 ≠ 0 := (SaddleKin.chart_pos _ _).ne'
  simp only [SaddleKin.turn,coords,SaddleKin.transform,SaddleKin.sm,SaddleKin.add,SaddleKin.sub,
    SaddleKin.cross,SaddleKin.point,SaddleKin.U,SaddleKin.B]
  fun_prop (disch := apply nz)

theorem tube {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f g : X × ℝ → Point} (hf : Continuous f) (hg : Continuous g)
    (sep : ∀ x ∈ K, f (x,0) ≠ g (x,0)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ K, f (x,s) ≠ g (x,s) := by
  obtain ⟨U,W,_,hw,sub,base,b⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := (0 : ℝ))) (isClosed_eq hf hg).isOpen_compl (by
      rintro ⟨x,s⟩ ⟨hx,hs⟩
      change s = 0 at hs
      subst s
      exact sep x hx)
  exact Filter.eventually_of_mem (hw.mem_nhds (base rfl)) fun s hs x hx =>
    b (show (x,s) ∈ U ×ˢ W from ⟨sub hx,hs⟩)

include lo in
theorem apart (i : A I) (j : B I) {P Q : V}
    (p : (rowChart S T w i).contains P) (q : (colChart S T w j).contains Q)
    {v : Blade I → ℝ} (u : Stage S T v) :
    leftAt S i (v (.inl i)) P ≠ rightAt T j (v (.inr j)) Q := by
  rcases u with ⟨v,h,rfl⟩|b
  · exact (chart S T w lo i j p q h).ne S.pos
  rcases b.cross with h|h
  · rw [h]
    exact (releaseL S T w lo i j p q (b.span _).1 (b.span _).2).ne S.pos
  rw [h]
  exact releaseR S T w lo i j p q (b.span _).1 (b.span _).2

#print axioms apart
#print axioms closed_material
#print axioms tube
end TriangleTree.Book.Clear
