import SourceEmitHard
import SourceSpace

namespace FreeNet.Source.Raw
open Complexity ConvexUnfolding Bridge Bridge.GateInit Bridge.SourceSpace
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length dropWord dropWord_polyTime
  dropWord_spec pairWords_ne_nil allWith allWith_polyTime allWith_spec)
open SectionI.Reg (rangeW rangeW_polyTime)
open Bridge.Emit (ones concat concat_spec concat_poly)
open Wire (every)

def record (r : Word) : List Word := if r = [] then [] else [firstWord r]
def records (w : Word) := (List.range w.length).flatMap fun i =>
  record (dropWord (pairWords w (ones i)))

private theorem list_scan (k : Nat) (xs : List Word) (h : xs.length ≤ k) :
    ((List.range k).flatMap fun i => record (encodeList (xs.drop i))) = xs := by
  induction k generalizing xs with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst xs
    rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    cases xs with
    | nil => simp [record,encodeList]
    | cons x xs =>
      simp only [List.drop_succ_cons,List.drop_zero]
      rw [ih xs (by simpa using h)]
      simp [record,encodeList,pairWords_ne_nil]

theorem records_ok (xs : List Word) : records (encodeList xs) = xs := by
  simp only [records,dropWord_spec,Emit.ones_length]
  exact list_scan _ _ (encodeList_length _)

theorem list_unique : Function.Injective encodeList := by
  intro xs ys h
  simpa only [records_ok] using congrArg records h

def emitRecord (w : Word) := encodeList (record (dropWord w))
def canonical (w : Word) := encodeList (records w)

theorem emitRecord_poly : PolyTime emitRecord := by
  refine polyTime_congr (fun w => ?_) (branch (eq_poly dropWord_polyTime (const_poly []))
    (const_poly []) (pair_poly (fp dropWord_polyTime) (const_poly [])))
  simp only [emitRecord,record,decide_eq_true_eq]
  split <;> rfl

theorem canonical_poly : PolyTime canonical := by
  have en := polyTime_comp (g:=rangeW) rangeW_polyTime (repeat_poly true polyTime_id)
  refine polyTime_congr (fun w => ?_) (concat_poly emitRecord_poly polyTime_id en)
  rw [concat_spec emitRecord (fun x => x) (fun x => rangeW (List.replicate x.length true)) w _ (Emit.range_spec w.length),List.flatMap_map]
  unfold canonical records
  generalize List.range w.length = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih,SectionI.Reg3.encodeList_append]
    rfl

variable {f g : Word → Word} {u : Word → Bool}

def scan (t : Word → Bool) (ctx a : Word) :=
  (records a).all (fun v => t (pairWords ctx v))

def requireList (t : Word → Bool) (ctx a : Word) :=
  decide (canonical a = a) && scan t ctx a

theorem scan_poly (hu : PolyTime (fun w => [u w])) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [scan u (f w) (g w)]) := by
  refine polyTime_congr (fun w => ?_) (polyTime_comp
    (allWith_polyTime (fun z => [u z]) hu) (pair_poly hf (polyTime_comp canonical_poly hg)))
  rw [canonical,allWith_spec]
  rfl

theorem require_poly (hu : PolyTime (fun w => [u w])) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [requireList u (f w) (g w)]) :=
  both (eq_poly (polyTime_comp canonical_poly hg) hg) (scan_poly hu hf hg)

theorem require_spec (t : Word → Bool) (ctx a : Word) :
    requireList t ctx a = true ↔ every a (fun v => t (pairWords ctx v) = true) := by
  rw [requireList,Bool.and_eq_true,decide_eq_true_eq,scan,List.all_eq_true]
  constructor
  · rintro ⟨h,p⟩
    exact ⟨_,h,p⟩
  · rintro ⟨xs,rfl,p⟩
    simp only [canonical,records_ok]
    exact ⟨trivial,p⟩

end FreeNet.Source.Raw
