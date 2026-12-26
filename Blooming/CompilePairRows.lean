import CompileContext
import CompileAffineTape
import CompileOffsets

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit Occurrence
open Bridge.Emit (ones ones_length)
open SectionE.RegisteredPairMaps

abbrev Duo := Σ x : Binary.File, Face x × Face x
def duo (z : Duo) := addr (addr (Binary.code z.1) z.2.1.val) z.2.2.val
def pick (b : Bool) (z : Duo) : Face z.1 := if b then z.2.2 else z.2.1
def every := Computes.extend duo (Computes.num (n:=fun z : Duo => z.1.length))

theorem duo_code : Computes duo (fun z => Binary.code z.1) :=
  ⟨_,firstWord_polyTime.comp firstWord_polyTime,fun z => by
    simp only [Function.comp_apply,duo,addr,firstWord_pair]⟩
theorem duo_size : Computes duo (fun z => ones z.1.length) :=
  (duo_code.map Indexed.faces_poly).change fun z => (Indexed.counts z.1).1
theorem pick_num (b : Bool) : Computes duo (fun z => ones (pick b z).val) := by
  cases b
  · exact ⟨_,secondWord_polyTime.comp firstWord_polyTime,fun z => by
      simp only [Function.comp_apply,duo,addr,firstWord_pair,secondWord_pair]; rfl⟩
  · exact ⟨_,secondWord_polyTime,fun z => secondWord_pair _ _⟩

section
variable {X : Type} {s : X → Word} {x : X → Binary.File}
    {d : ∀ z, Face (x z)} {n : X → ℕ}

theorem index_eq {i j : ∀ z, Fin (n z)}
    (h : Computes s (fun z => ones (i z).val)) (k : Computes s (fun z => ones (j z).val)) :
    Computes s (fun z => [decide (i z = j z)]) := by
  apply (h.combine k (fun a b => [decide (a = b)]) eq_poly).change
  intro z
  by_cases e : i z = j z
  · simp [e]
  have v : ones (i z).val ≠ ones (j z).val := by
    intro q
    exact e (Fin.ext (by simpa only [ones_length] using congrArg List.length q))
  simp [v,e]

theorem indexed_size (a : Computes s (fun z => Binary.code (x z)))
    (b : Computes s (fun z => ones (d z).val)) :
    Computes s (fun z => ones ((x z).get (d z)).length) :=
  ((a.pair b).map Indexed.slots_poly).change fun z => (Indexed.counts (x z)).2 (d z)

theorem indexed_term (a : Computes s (fun z => Binary.code (x z)))
    (b : Computes s (fun z => ones (d z).val)) (t : Option Bool) (k : Axis) :
    Computes (Computes.extend s (Computes.num (n:=fun z => ((x z).get (d z)).length)))
      (fun y => term (number (x y.1)) (.var (link (x y.1) t (d y.1) y.2 k))) := by
  let c := Computes.num (n:=fun z => ((x z).get (d z)).length)
  have h := ((a.pair b).weaken c).pair (Computes.inner s c)
  have r := (h.map (Indexed.index_poly t k)).map (one_poly 1 unary_poly)
  apply r.change
  intro y
  change one 1 (emitUnary (Indexed.index t k (Indexed.loc (x y.1) (d y.1) y.2))) = _
  rw [Indexed.index_ok,var]
end

theorem duo_eq : Computes duo (fun z => [decide (z.2.1 = z.2.2)]) :=
  index_eq (s:=duo) (n:=fun z : Duo => z.1.length) (i:=fun z => z.2.1) (j:=fun z => z.2.2)
    (pick_num false) (pick_num true)

theorem pick_size (b : Bool) : Computes duo (fun z => ones (z.1.get (pick b z)).length) :=
  indexed_size (x:=Sigma.fst) (d:=pick b) duo_code (pick_num b)
theorem pick_term (b : Bool) (t : Option Bool) (k : Axis) :
    Computes (Computes.extend duo (Computes.num (n:=fun z => (z.1.get (pick b z)).length)))
      (fun y => term (number y.1.1) (.var (link y.1.1 t (pick b y.1) y.2 k))) :=
  indexed_term (x:=Sigma.fst) (d:=pick b) duo_code (pick_num b) t k

theorem every_eq (b : Bool) : Computes every (fun y => [decide (y.2 = pick b y.1)]) :=
  index_eq (s:=every) (n:=fun y => y.1.1.length) (i:=fun y => y.2) (j:=fun y => pick b y.1)
    (Computes.inner duo _) ((pick_num b).weaken _)

theorem every_size : Computes every (fun y => ones (y.1.1.get y.2).length) :=
  indexed_size (s:=every) (x:=fun y => y.1.1) (d:=fun y => y.2)
    (duo_code.weaken _) (Computes.inner duo _)
theorem every_term (t : Option Bool) (k : Axis) :
    Computes (Computes.extend every (Computes.num (n:=fun y : Σ z : Duo, Face z.1 => (y.1.1.get y.2).length)))
      (fun z => term (number z.1.1.1) (.var (link z.1.1.1 t z.1.2 z.2 k))) :=
  indexed_term (s:=every) (x:=fun y => y.1.1) (d:=fun y => y.2)
    (duo_code.weaken _) (Computes.inner duo _) t k

#print axioms duo_size
#print axioms duo_eq
#print axioms pick_size
#print axioms pick_term
#print axioms every_size
#print axioms every_term
#print axioms every_eq
end FiniteDrawing.Compile.Serial
