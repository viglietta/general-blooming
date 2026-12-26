import SolverParseHead
import SolverUnary

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps LeanCanny
open Emit (ones)
variable {X : Type} {s : X → Word} {f : X → Data} {i : X → ℕ}

namespace Parse

theorem drop_space {xs : X → List Data} (h : Space s (fun x => args (xs x))) (hi : Short s i) :
    Space s (fun x => args ((xs x).drop (i x))) := by
  obtain ⟨w,hw,e⟩ := hi
  obtain ⟨c,k,b⟩ := h.length
  have le (v : List Data) : (args v.tail).length ≤ (args v).length := by
    cases v with
    | nil => exact le_rfl
    | cons a v => simp [args_cons]
  have a := Space.iterate (s:=args) xs List.tail w h rest hw (PolynomialBound.power c k) (by
    intro x j bound
    clear bound
    apply le_trans _ (b x)
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact (le _).trans ih)
  apply a.change
  intro x
  rw [e]
  have eq (j : ℕ) : List.tail^[j] (xs x) = (xs x).drop j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,List.tail_drop]
  rw [eq]

private abbrev Count := List Data × Word
private def code (z : Count) := pairWords (args z.1) z.2
private def count (z : Count) :=
  if (args z.1).headD false then true :: z.2
  else false :: code (z.1.tail,true::z.2)

private theorem count_space : Space code count := by
  have a : Space code (fun z => args z.1) :=
    (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
  have b : Space code (fun z => z.2) :=
    (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
  have done := (Space.poly (const_poly [true])).cat b
  have tail := rest.lift Prod.fst a
  exact (a.map (Emit.head_poly polyTime_id)).cond done
    ((Space.poly (const_poly [false])).cat (tail.pair done))

private theorem run (xs : List Data) (r n : ℕ) (h : (code (xs,ones r)).length ≤ n) :
    Orbit code count n (xs,ones r) (ones (xs.length+r)) := by
  induction xs generalizing r with
  | nil => exact .done h (by simp [count,args,List.headD])
  | cons a xs ih =>
    have e : (args (a::xs)).headD false = false := by rw [args_cons,toBits]; rfl
    have le : (code (xs,ones (r+1))).length ≤ n := by
      simp only [code,pairWords_length,args_cons,toBits,List.length_append,List.length_cons,
        Emit.ones_length] at h ⊢
      omega
    rw [List.length_cons,show xs.length+1+r = xs.length+(r+1) by omega]
    exact .next h (by simp only [count,e,ones,List.replicate_succ]; rfl) (ih (r+1) le)

theorem length_space : Space args (fun xs => ones xs.length) := by
  have boot := (Space.id args).pair (Space.poly (const_poly []))
  have bound := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 1)
  refine repeat_space_boot count_space (fun xs => (xs,[])) _ boot bound ?_
  intro xs
  exact run xs 0 _ (by simp [code,pairWords_length])
end Parse

namespace Space
theorem dataArgs (h : Space s (fun x => (f x).toBits)) :
    Space s (fun x => Parse.args (f x).asList) :=
  (h.map (Emit.tail_poly polyTime_id)).change fun x => by rw [Parse.toBits,List.tail_cons]

theorem childDataAt (h : Space s (fun x => (f x).toBits)) (hi : Short s i) :
    Space s (fun x => (((f x).asList[i x]?).getD Data.empty).toBits) := by
  apply (Parse.first.lift (fun x => (f x).asList.drop (i x)) (Parse.drop_space h.dataArgs hi)).change
  intro x
  rw [List.head?_drop]

theorem childData (h : Space s (fun x => (f x).toBits)) (j : ℕ) :
    Space s (fun x => (((f x).asList[j]?).getD Data.empty).toBits) :=
  h.childDataAt (Short.const s j)

theorem dataUnaryLength (h : Space s (fun x => (f x).toBits)) :
    Space s (fun x => ones (f x).asList.length) :=
  Parse.length_space.lift (fun x => (f x).asList) h.dataArgs

theorem dataLength (h : Space s (fun x => (f x).toBits)) :
    Short s (fun x => (f x).asList.length) := Short.ofUnary h.dataUnaryLength

#print axioms childDataAt
#print axioms childData
#print axioms dataLength
end Space
end Bridge.Workspace
