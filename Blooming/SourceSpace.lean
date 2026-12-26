import SourceSpaceStep

namespace Bridge.SourceSpace
open Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps Emit

def budget (n : Nat) := 2*n + 2 + (n+2)*(8*(n+1)+8)

theorem budget_poly : PolynomialBound budget := by
  have id := PolynomialBound.identity
  have two := PolynomialBound.constant 2
  have eight := PolynomialBound.constant 8
  exact ((two.mul id).add two).add ((id.add two).mul
    ((eight.mul (id.add (PolynomialBound.constant 1))).add eight))

variable {m : Nat}

theorem stack_bound {ks : List (Space.Frame (Bits m))} {d : Nat} (h : Space.Fits m ks d) :
    (stack ks).length ≤ ks.length * (8*m+8) := by
  induction h with
  | empty => simp [stack]
  | @cons ks f prev _ ih =>
    have depth := prev.depth
    simp only [stack,pending,List.length_cons,pairWords_length,Controller.length_field,
      ones_length,f.a.property,f.b.property]
    rw [Nat.succ_mul ks.length]
    omega

theorem size_bound {s : Space.State (Bits m)} (h : Space.Good m s) :
    (program s.1 s.2).length ≤ (m+1)*(8*m+8) := by
  rcases s with ⟨t,ks⟩
  have aux {d : Nat} (fit : Space.Fits m ks d) :
      d ≤ m ∧ (stack ks).length ≤ m*(8*m+8) := by
    have e := fit.depth
    exact ⟨by omega,Nat.le_trans (stack_bound fit) (Nat.mul_le_mul_right _ (by omega))⟩
  rw [Nat.succ_mul]
  cases t with
  | run d a b =>
    have ⟨hd,hk⟩ := aux (d := d) h
    simp only [program,run,pairWords_length,List.length_cons,ones_length,a.property,b.property]
    omega
  | more d i a b =>
    have ⟨hd,hk⟩ := aux (d := d+1) h.1
    simp only [program,more,pending,pairWords_length,List.length_cons,ones_length,
      Controller.length_field,a.property,b.property]
    omega
  | done v =>
    obtain ⟨d,fit⟩ := h
    have ⟨hd,hk⟩ := aux fit
    simp only [program,done,List.length_cons]
    omega

theorem code_bound (w : Word) (s : Space.State (Bits (width w))) (h : Space.Good (width w) s) :
    (code w s).length ≤ budget w.length := by
  have e := SectionF.RegisteredListFold.firstWord_double_length w
  have hm : width w ≤ w.length + 1 := by unfold width; omega
  simp only [code,packet,List.length_cons,pairWords_length,budget]
  have g : (program s.1 s.2).length ≤ (w.length+2)*(8*(w.length+1)+8) :=
    Nat.le_trans (size_bound h) (Nat.mul_le_mul (by omega) (by omega))
  omega

theorem stable {w : Word} {v b : Bool} (h : Reach (Space.Step (adj w) (decode m) m)
    (.done v,[]) (.done b,[])) : v = b := by
  suffices ∀ s t, Reach (Space.Step (adj w) (decode m) m) s t →
      s = (.done v,[]) → t = (.done v,[]) from by
    have e := this _ _ h rfl
    cases e
    rfl
  intro s t p
  induction p with
  | refl => exact id
  | @step x y z e _ ih =>
    intro hx
    subst x
    exact ih (Eq.symm e)

theorem trace (w : Word) :
    Cycle.Trace cycle (budget w.length) (boot w) (graph w) := by
  let m := width w
  let e := Space.Step (adj w) (decode m) m
  suffices ∀ s t, Reach e s t → Space.Good m s → t = (.done (graph w),[]) →
      Cycle.Trace cycle (budget w.length) (code w s) (graph w) from by
    rw [initial_code]
    exact this _ _ (Space.runs (adj w) (decode m) m m (init w) (goal w) []) .empty rfl
  intro s t p
  induction p with
  | refl s =>
    intro good eq
    subst s
    exact .finish (code_bound w _ good) (finish_step _ _)
  | @step s u t step rest ih =>
    intro good eq
    subst t
    by_cases last : ∃ b, s = (.done b,[])
    · obtain ⟨b,rfl⟩ := last
      have same : b = graph w := stable (w := w) (m := m) (.step step rest)
      subst b
      exact .finish (code_bound w _ good) (finish_step _ _)
    · have out := stack_step w s good (fun b h => last ⟨b,h⟩)
      have next : transition w s = u := step
      rw [next] at out
      have gu : Space.Good m u := Space.good_of_reach (.single step) good
      exact .next (code_bound w _ good) out (ih gu rfl)

theorem membership : TapeSpace.InPSPACE NCLWord.language := by
  have eq : NCLWord.language = fun w => graph w = true :=
    funext fun w => propext (graph_iff w).symm
  rw [eq]
  exact Cycle.space boot_poly cycle_poly budget_poly trace

end Bridge.SourceSpace

#print axioms Bridge.SourceSpace.membership
