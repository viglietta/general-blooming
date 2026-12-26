import SourceMarked
import SourceSpaceRead
import Bridge.EmitSlots

namespace FreeNet.Source.Wire
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open Bridge.Emit (ones ones_length lit key Var cnf cnf_spec cnf_poly row get_row)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (nthWord nthWord_polyTime encodeList)
open Bridge.SourceSpace (both either neg branch prepend fp sp headEq)
open SingleCut

variable {n : Nat} {f g : Word → Word} {u v : Word → Bool}

def packet (I : Instance n) (j : Marked.Clauses I) :=
  pairWords (NCLWord.encode I) (ones j.val)

def fetchInput (w : Word) := pairWords (cnf (firstWord w)) (secondWord w)
def fetched (w : Word) := nthWord (fetchInput w)

theorem fetchInput_poly : PolyTime fetchInput :=
  pair_poly (f := fun w => cnf (firstWord w)) (g := secondWord)
    (polyTime_comp (f:=firstWord) (g:=cnf) cnf_poly firstWord_polyTime) secondWord_polyTime

theorem fetched_poly : PolyTime fetched :=
  polyTime_comp (g := nthWord) (f:=fetchInput) nthWord_polyTime fetchInput_poly

theorem fetched_spec (I : Instance n) (j : Marked.Clauses I) :
    fetched (packet I j) = row (I.problem.cnf.get j) := by
  rw [fetched,fetchInput,packet,firstWord_pair,secondWord_pair,cnf_spec,get_row]
  simp [List.getD_eq_getElem?_getD,j.isLt]

def secondLit (w : Word) :=
  if decide (secondWord w = []) then firstWord w else firstWord (secondWord w)

def pick (w : Word) : Tag → Word
  | .a => firstWord w
  | .b => secondLit w
  | .c => if decide (secondWord (secondWord w) = []) then secondLit w
          else firstWord (secondWord (secondWord w))

theorem secondLit_poly (hf : PolyTime f) : PolyTime (fun w => secondLit (f w)) :=
  branch (eq_poly (sp hf) (const_poly [])) (fp hf) (fp (sp hf))

theorem pick_poly (hf : PolyTime f) (t : Tag) : PolyTime (fun w => pick (f w) t) := by
  cases t
  · exact fp hf
  · exact secondLit_poly hf
  · exact branch (eq_poly (sp (sp hf)) (const_poly [])) (secondLit_poly hf) (fp (sp (sp hf)))

theorem pick_spec (C : SingleCut.Marked.Clause (Var n))
    (hp : 0 < C.length) (hw : C.length ≤ 3) (t : Tag) :
    pick (row C) t = lit (triple (.inr false,false) C t) := by
  have z : secondWord [] = [] := (SectionE.RegisteredPairMaps.projections_malformed [] rfl).2
  have ne (x y : Word) : pairWords x y ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [Complexity.pairWords_length] at this
  match C with
  | [] => contradiction
  | [_] | [_,_] | [_,_,_] =>
    cases t <;> simp [row,encodeList,pick,secondLit,triple,z,ne]
  | _::_::_::_::_ => simp at hw; omega

def inp (t : Tag) (w : Word) := pick (fetched w) t

theorem inp_poly (t : Tag) : PolyTime (inp t) := pick_poly fetched_poly t

theorem inp_spec (I : Instance n) (j : Marked.Clauses I) (t : Tag) :
    inp t (packet I j) = lit (Marked.table I j t) := by
  rw [inp,fetched_spec]
  exact pick_spec _ (I.problem.nonempty _ (List.get_mem _ _))
    (SingleCut.Marked.width_bound _ _ _ (List.get_mem _ _)) _

def same (x y : Word) :=
  !decide (x.tail = y.tail) || decide (x.headD false = y.headD false)

def coherent (w : Word) :=
  same (inp .a w) (inp .b w) && same (inp .a w) (inp .c w) &&
    same (inp .b w) (inp .c w)

theorem same_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [same (f w) (g w)]) :=
  either (neg (eq_poly (Emit.tail_poly hf) (Emit.tail_poly hg))) (headEq hf hg)

theorem coherent_poly : PolyTime (fun w => [coherent w]) :=
  both (both (same_poly (inp_poly .a) (inp_poly .b)) (same_poly (inp_poly .a) (inp_poly .c)))
    (same_poly (inp_poly .b) (inp_poly .c))

theorem same_spec (a b : SingleCut.Marked.Lit (Var n)) :
    same (lit a) (lit b) = true ↔ (a.1 = b.1 → a.2 = b.2) := by
  have ek : key a.1 = key b.1 ↔ a.1 = b.1 := ⟨Emit.key_inj,congrArg _⟩
  simp [same,lit,ek]
  tauto

theorem coherent_spec (I : Instance n) (j : Marked.Clauses I) :
    coherent (packet I j) = true ↔ Consistent (Marked.table I j) := by
  simp only [coherent,inp_spec,Bool.and_eq_true,same_spec]
  constructor
  · intro h s t
    cases s <;> cases t <;> grind
  · exact fun h => ⟨⟨h _ _,h _ _⟩,h _ _⟩

def state (b : Bool) (w index : Word) :=
  if index.headD false then b else ((firstWord w).drop index.tail.length).headD false

theorem state_poly (b : Bool) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [state b (f w) (g w)]) := by
  refine polyTime_congr (fun w => ?_) (cond_poly hg (const_poly [b])
    (Emit.head_poly (drop_poly (fp hf) (Emit.tail_poly hg))))
  simp only [state]; split <;> rfl

theorem state_spec (b : Bool) (I : Instance n) (i : Var n) :
    state b (NCLWord.encode I) (key i) = SingleCut.Marked.pack I.start b b i := by
  cases i with
  | inl i => simp [state,key,SingleCut.Marked.pack,List.head?_drop]
  | inr i => cases i <;> rfl

def permitted (b : Bool) (t : Tag) (w : Word) :=
  !(coherent w) || decide (state b (firstWord w) (inp t w).tail = (inp t w).headD false)

theorem bool_eq (hu : PolyTime (fun w => [u w])) (hv : PolyTime (fun w => [v w])) :
    PolyTime (fun w => [decide (u w = v w)]) := headEq hu hv

theorem permitted_poly (b : Bool) (t : Tag) : PolyTime (fun w => [permitted b t w]) :=
  either (neg coherent_poly)
    (bool_eq (state_poly b firstWord_polyTime (Emit.tail_poly (inp_poly t)))
      (Emit.head_poly (inp_poly t)))

theorem permitted_spec (I : Instance n) (j : Marked.Clauses I) (b : Bool) (t : Tag) :
    permitted b t (packet I j) = true ↔
      accepts (Marked.table I j) (SingleCut.Marked.pack I.start b b) t := by
  rw [permitted,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,coherent_spec,inp_spec]
  simp only [lit,List.tail_cons,List.headD_cons,packet,firstWord_pair,state_spec,
    decide_eq_true_eq,accepts]
  tauto

def localBit (b : Bool) (p : Port) (w : Word) :=
  if permitted b .a w then witness .a p
  else if permitted b .b w then witness .b p else witness .c p

theorem local_poly (b : Bool) (p : Port) : PolyTime (fun w => [localBit b p w]) := by
  refine polyTime_congr (fun w => ?_) (branch (permitted_poly b .a)
    (const_poly [witness .a p]) (branch (permitted_poly b .b)
      (const_poly [witness .b p]) (const_poly [witness .c p])))
  simp only [localBit]; split_ifs <;> rfl

private theorem choice_spec (a b : Bool) (A B : Prop) [Decidable A] [Decidable B]
    (ha : a = true ↔ A) (hb : b = true ↔ B) (p : Port) :
    (if a then witness .a p else if b then witness .b p else witness .c p) =
      witness (if A then .a else if B then .b else .c) p := by
  by_cases h : A
  · rw [ite_eq_left (ha.mpr h),ite_eq_left h]
  rw [ite_eq_right (mt ha.mp h),ite_eq_right h]
  by_cases k : B
  · rw [ite_eq_left (hb.mpr k),ite_eq_left k]
  rw [ite_eq_right (mt hb.mp k),ite_eq_right k]

theorem local_spec (I : Instance n) (j : Marked.Clauses I) (b : Bool) (p : Port) :
    localBit b p (packet I j) =
      encode (Marked.table I) (SingleCut.Marked.pack I.start b b) (pin j p) := by
  change _ = witness (choice (Marked.table I) (SingleCut.Marked.pack I.start b b) j) p
  classical
  unfold localBit choice
  exact choice_spec _ _ _ _ (permitted_spec I j b .a) (permitted_spec I j b .b) p

end FreeNet.Source.Wire
