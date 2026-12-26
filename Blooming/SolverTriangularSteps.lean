import SolverTriangularEffective
import SolverTriangularEvaluate

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero.Sweep
open SectionTerms (onVector)
open Bridge.Emit (ones)
noncomputable section

private theorem fields (v b r : ℕ) (h : r < b+1) :
    first b (r+v*(b+1)) = r ∧ (r+v*(b+1))/(b+1) = v := by
  unfold first
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,Nat.add_mul_div_right _ _
    (Nat.succ_pos _),Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

theorem menu_root {i a M N : ℕ} {c : Polar.Table} {z : Fin i → ℝ} {t : ℝ} :
    (menu i a M N c).Root z t ↔ Cut a M N c z t := by
  constructor
  · rintro ⟨w,hw,yes⟩
    have a' : first M w ≤ M := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have b' : second M N w ≤ N := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have u' : offset M N w < (M+1)^a := (Nat.div_lt_iff_lt_mul (Nat.succ_pos N)).mpr
      ((Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr hw)
    exact ⟨_,a',_,b',_,u',yes⟩
  · rintro ⟨A,hA,B,hB,u,hu,yes⟩
    let v := B+u*(N+1)
    let w := A+v*(M+1)
    have left := fields v M A (Nat.lt_succ_of_le hA)
    have right := fields u N B (Nat.lt_succ_of_le hB)
    have f : first M w = A := left.1
    have g : second M N w = B := by
      change first N (w/(M+1)) = B
      rw [show w/(M+1) = v from left.2]
      exact right.1
    have e : offset M N w = u := by
      rw [offset,show w/(M+1) = v from left.2]
      exact right.2
    have lt : w < (M+1)^a*(N+1)*(M+1) := by
      rw [← Nat.div_lt_iff_lt_mul (Nat.succ_pos M),← Nat.div_lt_iff_lt_mul (Nat.succ_pos N)]
      exact e.trans_lt hu
    exact ⟨w,lt,by simpa only [menu,f,g,e,atLine] using yes⟩

variable {X : Type} {s : X → Word} {k n : X → ℕ} {P t : X → Term}

theorem steps (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ m : ∀ x, Menu (k x), Menu.Read s m ∧ ∀ x (z : Fin (k x) → ℝ),
      IsCompact (domain (n x) (P x) z) → ∀ I : Set ℝ, IsOpen I →
      (∀ v ∈ I, ¬ (m x).Root z v) →
        Regular (domain (n x) (P x) z) (onVector (n x) (t x)) I := by
  obtain ⟨L,A,p,M,B,c,hL,hA,pr,hM,hB,cr,reg⟩ := effective hn hk hp ht
  have a := menu_read (c:=p) hk hn.unarySucc hL hA pr
  have b := menu_read (c:=c) hk (hn.unaryAdd hn).unarySucc.unarySucc hM hB cr
  refine ⟨_,a.union b,fun x z comp I op clear => reg x z comp I op ?_⟩
  intro v hv
  have h := clear v hv
  rwa [Menu.root_union,menu_root,menu_root,not_or] at h

#print axioms steps
end
end Bridge.Workspace.Triangular.BoxCut
