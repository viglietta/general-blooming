import CompileOffsets

namespace FiniteDrawing.Compile.Indexed
open Occurrence

variable (x : Binary.File) (d : Face x) (j : Slot x d) (t : Bool) (k : Axis)
  (i : Fin (Register.count (expr x d j t k)))

theorem at_register :
    At (chunk x d j k) (Sum.inr ⟨t,i⟩) (shift x d j k (some t) + i.val) := by
  have e : At (List.finRange (Register.count (expr x d j t k))) i i.val :=
    ⟨_,_,At.fin i,by simp [At.early]⟩
  have a := e.map (fixed x d j k t)
  cases t with
  | false =>
    have g := a.left ((List.finRange (Register.count (expr x d j true k))).map
      (fixed x d j k true) ++ [])
    exact At.cons _ (g.map Sum.inr)
  | true =>
    have h := At.cons (Sum.inl ()) ((At.right
      ((List.finRange (Register.count (expr x d j false k))).map (fixed x d j k false))
      (a.left [])).map Sum.inr)
    simp only [List.length_map,List.length_finRange] at h
    rw [shift,add_assoc]
    exact h

theorem at_axis {c : Cells x d j k} {n : ℕ} (u : At (chunk x d j k) c n) :
    At (bundle x d j) ⟨k,c⟩ (beforeAxis x d j k + n) := by
  have a := u.map (col x d j k)
  unfold bundle
  rw [List.sigma_cons,List.sigma_cons,List.sigma_cons]
  cases k with
  | x => rw [beforeAxis,Nat.zero_add]; exact a.left _
  | y =>
    rw [beforeAxis,← List.length_map (f:=col x d j .x)]
    exact At.right _ (a.left _)
  | z =>
    have h := At.right ((chunk x d j .x).map (col x d j .x))
      (At.right ((chunk x d j .y).map (col x d j .y)) (a.left []))
    simp only [List.length_map] at h
    rw [beforeAxis,Nat.add_assoc]
    exact h

theorem shift_ok :
    (number x (fixedWire x d j k t i)).val =
      (number x (Serial.link x (some t) d j k)).val + i.val := by
  have a := at_axis x d j k (at_register x d j t k i)
  have h := At.sum (panel x) d (At.sum (bundle x d) j a)
  rw [address,prior]
  simp only [Nat.add_assoc]
  exact number_at x h

#print axioms shift_ok
end FiniteDrawing.Compile.Indexed
