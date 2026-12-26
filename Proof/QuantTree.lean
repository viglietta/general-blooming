import QuantPair
import ApproxTree

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

def Prepared (d m : ℕ) : Pattern → Quad → Prop
  | .endBranch, _ => True
  | .split x y l r, q =>
    Joint d m q x y ∧ Prepared d m l (q.left x y) ∧ Prepared d m r (q.right x y)

def depth : Pattern → ℕ
  | .endBranch => 0
  | .split _ _ l r => max (depth l) (depth r) + 1

def budget (k d m H : ℕ) := k + H * cost d m

theorem tree {d m k H K : ℕ} {ε : ℝ} (T : Pattern) {s : Boundary} {q : Quad}
    (g : Prepared d m T q) (ht : depth T ≤ H) (a : Acc (budget k d m H) s q)
    (n : budget k d m H ≤ K) (e : step k < ε) : ∃ P : Instructions, Realizes s ε K T P := by
  induction T generalizing q s H with
  | endBranch => exact ⟨.stop,a.2.2.2.2⟩
  | split x y l r left right =>
    rw [depth] at ht
    cases H with
    | zero => omega
    | succ h =>
      have t : budget k d m (h+1) = budget k d m h + cost d m := by
        simp [budget,Nat.succ_mul,add_assoc]
      rw [t] at a n
      obtain ⟨j,gl,gr⟩ := g
      obtain ⟨z,sz,ok,x₀,y₀,h₁,h₂⟩ := pair_point j a
      have u : budget k d m h ≤ K := by omega
      obtain ⟨p,hp⟩ := left gl (H:=h) (by omega) h₁ u
      obtain ⟨v,hv⟩ := right gr (H:=h) (by omega) h₂ u
      have t₀ : step (budget k d m h) < ε :=
        (step_down (show k ≤ budget k d m h by unfold budget; omega)).trans_lt e
      exact ⟨.node z p v,sz.mono n,ok,point_close x₀ t₀,point_close y₀ t₀,hp,hv⟩

theorem realize {d m k : ℕ} (T : Pattern) {s : Boundary} {q : Quad}
    (g : Prepared d m T q) (a : Acc (budget (k+1) d m (depth T)) s q) :
    ∃ P : Instructions, Realizes s (step k) (budget (k+1) d m (depth T)) T P := by
  apply tree T g le_rfl a le_rfl
  rw [step_split,show step 1 = 1/2 by norm_num [step]]
  linarith only [step_pos k]

#print axioms tree
#print axioms realize
end SaddleMount.TrianglePair.Approx.Quant
end
