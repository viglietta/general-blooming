import ClearArithmetic

namespace PairedInteger
open Complexity ConvexUnfolding ExplicitFile
open SectionF.RegisteredListFold
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)

theorem concat (x y : List Word) : encodeList (x ++ y) = encodeList x ++ encodeList y := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    change pairWords a (encodeList (l ++ y)) = pairWords a (encodeList l) ++ encodeList y
    rw [ih]
    simp [pairWords]

variable {X A B : Type} {s : X → Word} {l : X → List A} {f : A → Word} {g : B → Word}

abbrev under (s : X → Word) (f : A → Word) := Computes.extend s (A:=fun _ => A) (fun _ => f)

theorem joinLists (u : X → A → List B)
    (h : Computes s (fun x => pack f (l x)))
    (a : Computes (under s f) (fun y => pack g (u y.1 y.2))) :
    Computes s (fun x => pack g ((l x).flatMap (u x))) := by
  apply (Computes.many (fun x i => pack g (u x i)) h a).change
  intro x
  generalize l x = xs
  induction xs with
  | nil => rfl
  | cons i t ih =>
    simp only [pack,List.flatMap_cons,List.map_append,concat] at *
    rw [ih]

theorem mapLists (u : X → A → B)
    (h : Computes s (fun x => pack f (l x)))
    (a : Computes (under s f) (fun y => g (u y.1 y.2))) :
    Computes s (fun x => pack g ((l x).map (u x))) := by
  apply (joinLists (g:=g) (fun x i => [u x i]) h (a.pair (Computes.const _ []))).change
  intro x
  apply congrArg (pack g)
  generalize l x = xs
  induction xs with
  | nil => rfl
  | cons i t ih => simp [List.flatMap_cons,ih]

def denominators (qs : List ℚ) := pack (fun q : ℚ => digits q.den) qs

theorem components_bits {v : X → Triple} (h : Computes s (fun x => vcode (v x))) :
    Computes s (fun x => denominators (components (v x))) := by
  unfold vcode qcode at h
  exact h.fst.snd.snd.pair (h.snd.fst.snd.snd.pair
    (h.snd.snd.snd.snd.pair (Computes.const _ [])))

def six (e : Entry) := components e.1 ++ components e.2

theorem six_bits {e : X → Entry} (h : Computes s (fun x => ecode (e x))) :
    Computes s (fun x => denominators (six (e x))) := by
  unfold ecode at h
  apply ((components_bits h.fst).cat (components_bits h.snd)).change
  intro x
  rw [six,denominators,denominators,denominators,pack,pack,pack,List.map_append,concat]

theorem common_bits {m : X → Mesh} (a : Computes s (fun x => mesh (m x))) :
    Computes s (fun x => digits (common (m x))) := by
  have h : Computes s (fun x => pack ecode (m x).flatten) := by
    apply (joinLists (g:=ecode) (f:=rows) (l:=m) (fun _ r => r) a
      (Computes.inner s (A:=fun _ => List Entry) (fun _ => rows))).change
    intro x
    simp
  have e := joinLists (g:=fun q : ℚ => digits q.den) (fun _ => six) h
    (six_bits (s:=under s ecode) (e:=fun y => y.2) (Computes.inner s (A:=fun _ => Entry) (fun _ => ecode)))
  apply product_bits (ns:=fun x => (scalars (m x)).map Rat.den)
  unfold six at e
  simpa only [pack,scalars,List.map_map,Function.comp_def] using! e

#print axioms common_bits
end PairedInteger
