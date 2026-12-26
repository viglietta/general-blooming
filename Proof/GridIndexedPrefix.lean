import GridIndexedPanel

namespace SaddleMount.TrianglePair.Wing.Zig
open ExplicitNormal EffectivePlane Approx Approx.Quant
variable {α : Type}

def read (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) (i : Fin ws.length) :=
  let w := ws.get ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  let v := ws.get i
  let pref := ws.tail.take (i.val-1)
  let b := Wing.fold g K (w.launch g K s) pref
  if i.val = 0 then initial g K s v else ordinary g K b v

theorem rest_length (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :
    (rest g K s ws).length = ws.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => simp only [rest,List.length_cons,ih]

theorem batch_length (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :
    (batch g K s ws).length = ws.length := by
  cases ws with
  | nil => rfl
  | cons w ws => simp only [batch,List.length_cons,rest_length]

theorem rest_at (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) (i : ℕ)
    (h : i < ws.length) :
    (rest g K s ws)[i]'(by rwa [rest_length]) =
      ordinary g K (Wing.fold g K s (ws.take i)) ws[i] := by
  induction ws generalizing s i with
  | nil => simp at h
  | cons w ws ih =>
    cases i
    · rfl
    rename_i i
    exact ih _ _ (Nat.lt_of_succ_lt_succ h)

theorem list_eq (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :
    (List.finRange ws.length).map (read g K s ws) = batch g K s ws := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_finRange,batch_length]
  intro i hi h
  simp only [List.getElem_map,List.getElem_finRange]
  cases ws with
  | nil => simp [batch] at h
  | cons w ws =>
    cases i
    · rfl
    rename_i i
    exact (rest_at g K (w.launch g K s) ws i
      (by rw [batch_length,List.length_cons] at h; omega)).symm

end SaddleMount.TrianglePair.Wing.Zig

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n k m e B p : X → ℕ} {g : ∀ x, Fin (n x) → V}
  {h : ∀ x, Hub (Fin (n x))} {l r : X → V}
open SectionF.RegisteredListFold (nthWord_polyTime)
open Bridge.Emit (size_poly size_spec)

section
variable {A : X → Type} {c : ∀ x, A x → Word} {l : ∀ x, List (A x)}

theorem count_of (a : Computes s (fun x => pack (c x) (l x))) :
    Tally s (fun x => (l x).length) := by
  apply (a.map size_poly).change
  intro x
  rw [pack,size_spec,List.length_map]

theorem get_of (a : Computes s (fun x => pack (c x) (l x)))
    {i : ∀ x, Fin (l x).length} (u : Tally s (fun x => (i x).val)) :
    Computes s (fun x => c x ((l x).get (i x))) := by
  apply ((a.pair u).map nthWord_polyTime).change
  intro x
  exact FiniteDrawing.Compile.Indexed.lookup (c x) (l x) (i x)

theorem take_of (a : Computes s (fun x => pack (c x) (l x)))
    (t : Tally s m) (h : ∀ x, m x ≤ (l x).length) :
    Computes s (fun x => pack (c x) ((l x).take (m x))) := by
  let idx := Computes.num (n:=m)
  let src := Computes.extend s idx
  let ix := fun x (i : Fin (m x)) => (⟨i.val,i.isLt.trans_le (h x)⟩ : Fin (l x).length)
  have q := get_of (s:=src) (A:=fun y => A y.1) (l:=fun y => l y.1) (c:=fun y => c y.1)
    (i:=fun y => ix y.1 y.2) (a.weaken idx) (Computes.inner s idx)
  apply (each (j:=c) (f:=idx) (l:=fun x => List.finRange (m x))
    (fun x i => (l x).get (ix x i)) t.range q).change
  intro x
  apply congrArg (pack _)
  apply List.ext_getElem
  · simp [min_eq_left (h x)]
  intro i hi hj
  simp [ix]

theorem tail_of (a : Computes s (fun x => pack (c x) (l x))) :
    Computes s (fun x => pack (c x) (l x).tail) := by
  apply (a.map SectionE.RegisteredPairMaps.secondWord_polyTime).change
  intro x
  cases l x with
  | nil => rfl
  | cons _ _ => exact SectionE.RegisteredPairMaps.secondWord_pair _ _
end

#print axioms take_of
end PairedInteger.PathList
end
