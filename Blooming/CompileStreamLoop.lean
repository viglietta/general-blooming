import CompileContext
import CompileStream

namespace FiniteDrawing.Compile.Serial.Computes
open Complexity ConvexUnfolding Sweep
open Bridge.Emit (ones)
open SectionF.RegisteredListFold (encodeList)

private theorem trailing {I : Type} (l : List I) (w : Word) :
    w ++ l.flatMap (fun _ => w) = l.flatMap (fun _ => w) ++ w := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons,List.append_assoc,← ih]

private theorem stream_fold {I J : Type} (d : J → Word) (op : Test J → Test J → Test J)
    (k : ℕ) (eq : ∀ p q, stream d (op p q) =
      encodeList [raw (beginNode k)] ++ stream d p ++ stream d q ++ encodeList [raw [true]])
    (u : I → Test J) (v : Test J) (l : List I) :
    l.flatMap (fun i => encodeList [raw (beginNode k)] ++ stream d (u i)) ++ stream d v ++
        l.flatMap (fun _ => encodeList [raw [true]]) =
      stream d (l.foldr (fun i z => op (u i) z) v) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,eq,← ih,List.flatMap_cons,List.flatMap_cons,trailing]
    simp only [List.append_assoc]

variable {X : Type} {s : X → Word} {A B : X → Type}
  {c : ∀ x, A x → Word} {d : ∀ x, B x → Word} {l : ∀ x, List (A x)}

theorem sBot (s : X → Word) (c : ∀ x, A x → Word) :
    Computes s (fun x => stream (c x) .bot) := const s streamBot
theorem sAtom {p : ∀ x, A x} (b : Bool) (h : Computes s (fun x => c x (p x))) :
    Computes s (fun x => stream (c x) (.atom (p x) b)) :=
  h.map (streamAtom_poly b polyTime_id)
variable {p q : ∀ x, Test (A x)}
theorem sNeg (h : Computes s (fun x => stream (c x) (p x))) :
    Computes s (fun x => stream (c x) (.neg (p x))) :=
  (h.map (streamNeg_poly polyTime_id)).change fun x => streamNeg_ok (c x) (p x)
theorem sBoth (h : Computes s (fun x => stream (c x) (p x)))
    (i : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (.both (p x) (q x))) :=
  (h.combine i streamBoth streamBoth_poly).change fun x => streamBoth_ok (c x) (p x) (q x)
theorem sEither (h : Computes s (fun x => stream (c x) (p x)))
    (i : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (.either (p x) (q x))) :=
  (h.combine i streamEither streamEither_poly).change fun x => streamEither_ok (c x) (p x) (q x)

private theorem fold_stream (op : ∀ x, Test (B x) → Test (B x) → Test (B x))
    (k : ℕ) (eq : ∀ x p q, stream (d x) (op x p q) =
      encodeList [raw (beginNode k)] ++ stream (d x) p ++ stream (d x) q ++ encodeList [raw [true]])
    (u : ∀ x, A x → Test (B x)) (v : ∀ x, Test (B x))
    (ls : Computes s (fun x => encodeList ((l x).map (c x))))
    (h : Computes (extend s c) (fun y => stream (d y.1) (u y.1 y.2)))
    (b : Computes s (fun x => stream (d x) (v x))) :
    Computes s (fun x => stream (d x) ((l x).foldr (fun i z => op x (u x i) z) (v x))) := by
  have a := many (fun x i => encodeList [raw (beginNode k)] ++ stream (d x) (u x i))
    ls ((const _ _).cat h)
  have z := many (fun _ _ => encodeList [raw [true]]) ls (const _ _)
  exact ((a.cat b).cat z).change fun x => stream_fold (d x) (op x) k (eq x) (u x) (v x) (l x)

theorem orList (u : ∀ x, A x → Test (B x)) (v : ∀ x, Test (B x))
    (ls : Computes s (fun x => encodeList ((l x).map (c x))))
    (h : Computes (extend s c) (fun y => stream (d y.1) (u y.1 y.2)))
    (b : Computes s (fun x => stream (d x) (v x))) :
    Computes s (fun x => stream (d x) ((l x).foldr (fun i z => Test.either (u x i) z) (v x))) :=
  fold_stream (fun _ => .either) 5 (fun x p q => (streamEither_ok (d x) p q).symm) u v ls h b

theorem andList (u : ∀ x, A x → Test (B x))
    (ls : Computes s (fun x => encodeList ((l x).map (c x))))
    (h : Computes (extend s c) (fun y => stream (d y.1) (u y.1 y.2))) :
    Computes s (fun x => stream (d x) (each (l x) (u x))) :=
  fold_stream (fun _ => .both) 4 (fun x p q => (streamBoth_ok (d x) p q).symm)
    u (fun _ => trueF) ls h (sBot s d).sNeg

variable {m : X → ℕ}
theorem allFin (u : ∀ x, Fin (m x) → Test (A x))
    (sz : Computes s (fun x => ones (m x)))
    (h : Computes (extend s (num (n:=m))) (fun y => stream (c y.1) (u y.1 y.2))) :
    Computes s (fun x => stream (c x) (Compile.allFin (m x) (u x))) :=
  andList u sz.range h

theorem anyFin (u : ∀ x, Fin (m x) → Test (A x))
    (sz : Computes s (fun x => ones (m x)))
    (h : Computes (extend s (num (n:=m))) (fun y => stream (c y.1) (u y.1 y.2))) :
    Computes s (fun x => stream (c x) (Compile.any (List.finRange (m x)) (u x))) :=
  (allFin (c:=c) (fun x i => .neg (u x i)) sz h.sNeg).sNeg

#print axioms orList
#print axioms allFin
#print axioms anyFin
end FiniteDrawing.Compile.Serial.Computes
