import QuantFaceTime

namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open SectionE.RegisteredPairMaps

def select {m : ℕ} (i : Fin m) (v : Fin m × V) :=
  if i = v.1 then pairWords (vcode v.2) [] else []

theorem select_spec {m : ℕ} (i : Fin m) (g : Fin m → V) (l : List (Fin m × V)) :
    firstWord (l.flatMap (select i) ++ pairWords (vcode (g i)) []) =
      vcode (assign g l i) := by
  induction l with
  | nil => exact firstWord_pair _ _
  | cons v l ih =>
    obtain ⟨j,p⟩ := v
    rw [List.flatMap_cons,List.append_assoc,select,assign]
    by_cases h : i = j
    · simp only [h,↓reduceIte]
      rw [show ∀ w u : Word, pairWords w [] ++ u = pairWords w u by intros; simp [pairWords],
        firstWord_pair]
    · simpa only [h,↓reduceIte,List.nil_append] using ih

variable {X : Type} {s : X → Word} {n : X → ℕ} {g : ∀ x, Fin (n x) → V}
  {ps : ∀ x, List (Fin (n x) × V)} {i : ∀ x, Fin (n x)}

theorem select_time {v : ∀ x, Fin (n x) × V}
    (a : Computes s (fun x => tag (i x))) (b : Computes s (fun x => vertexCode (v x))) :
    Computes s (fun x => select (i x) (v x)) := by
  have a₁ : Tally s (fun x => (i x).val) := a
  have b₁ : Tally s (fun x => (v x).1.val) := b.fst
  apply ((a₁.asRat.eq b₁.asRat).choose (b.snd.pair (Computes.const s [])) (Computes.const s [])).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,Nat.cast_inj,select,Fin.val_inj]

theorem lookup_time (t : Table s g) (l : Computes s (fun x => pack vertexCode (ps x)))
    (a : Computes s (fun x => tag (i x))) :
    VecQ s (fun x => assign (g x) (ps x) (i x)) := by
  let c := fun x => vertexCode (m:=n x)
  let ctx := Computes.extend s c
  have h : Computes ctx (fun p => select (i p.1) p.2) :=
    select_time (s:=ctx) (n:=fun p => n p.1) (i:=fun p => i p.1) (v:=fun p => p.2)
      (a.weaken c) (Computes.inner s c)
  have d := Computes.many (c:=c) (l:=ps) (fun x => select (i x)) l h
  apply ((d.cat ((t.point a).pair (Computes.const s []))).map firstWord_polyTime).change
  intro x
  exact select_spec _ _ _

theorem range_eq {m : ℕ} {A : Type} (g : Fin m → A) :
    (List.finRange m).map g = List.ofFn g := by
  apply List.ext_getElem
  · simp
  intro i h l
  simp

theorem Table.size (t : Table s g) : Tally s n := by
  simpa only [List.length_ofFn] using packedLength t

theorem table_time (t : Table s g) (l : Computes s (fun x => pack vertexCode (ps x))) :
    Table s (fun x => assign (g x) (ps x)) := by
  let idx := Computes.num (n:=n)
  let ctx := Computes.extend s idx
  have u : Table ctx (n:=fun p => n p.1) (fun p => g p.1) := t.weaken idx
  have v := lookup_time (s:=ctx) (n:=fun p => n p.1) (i:=fun p => p.2) (ps:=fun p => ps p.1) u
    (l.weaken idx) (Computes.inner s idx)
  apply (packedRange (code:=vcode) t.size (fun x => assign (g x) (ps x)) v).change
  intro x
  rw [range_eq]

#print axioms table_time
end PairedInteger.PathList
