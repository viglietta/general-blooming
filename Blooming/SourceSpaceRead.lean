import Bridge.EmitRead
import Bridge.TapeCycle

namespace Bridge.SourceSpace
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration

variable {f g : Word → Word} {u v : Word → Bool}

theorem fp (hf : PolyTime f) : PolyTime (fun w => firstWord (f w)) :=
  firstWord_polyTime.comp hf
theorem sp (hf : PolyTime f) : PolyTime (fun w => secondWord (f w)) :=
  secondWord_polyTime.comp hf
theorem both (hu : PolyTime (fun w => [u w])) (hv : PolyTime (fun w => [v w])) :
    PolyTime (fun w => [u w && v w]) := bool_poly (· && ·) hu hv
theorem either (hu : PolyTime (fun w => [u w])) (hv : PolyTime (fun w => [v w])) :
    PolyTime (fun w => [u w || v w]) := bool_poly (· || ·) hu hv
theorem neg (hu : PolyTime (fun w => [u w])) : PolyTime (fun w => [!(u w)]) :=
  bool_poly (fun a _ => !a) hu (const_poly [])
theorem branch (hu : PolyTime (fun w => [u w])) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => if u w then f w else g w) := cond_poly hu hf hg
theorem prepend (hu : PolyTime (fun w => [u w])) (hf : PolyTime f) :
    PolyTime (fun w => u w :: f w) := cat_poly hu hf
theorem headEq (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [decide ((f w).headD false = (g w).headD false)]) :=
  bool_poly (fun a b => decide (a = b)) hf hg
theorem amt (hf : PolyTime f) : PolyTime (fun w => amount (f w)) := amount_poly.comp hf
theorem aft (hf : PolyTime f) : PolyTime (fun w => after (f w)) := after_poly.comp hf
theorem skip (hf : PolyTime f) : PolyTime (fun w => skipLit (f w)) := skipLit_poly.comp hf

def indexOK (x w : Word) :=
  decide (w = amount w ++ false :: after w) && !decide (x.drop (amount w).length = [])
def litOK (x w : Word) :=
  !decide (w = []) && indexOK x w.tail
def on (x w : Word) :=
  decide ((x.drop (amount w.tail).length).headD false = w.headD false)

def validNode (x w : Word) :=
  let a := w.tail
  let b := skipLit a
  let c := skipLit b
  !decide (w = []) && litOK x a && litOK x b && litOK x c &&
    (on x a || (if w.headD false then on x b && on x c else on x b || on x c))

theorem index_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [indexOK (f w) (g w)]) :=
  both (eq_poly hg (cat_poly (amt hg) (cat_poly (const_poly [false]) (aft hg))))
    (neg (eq_poly (drop_poly hf (amt hg)) (const_poly [])))

theorem lit_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [litOK (f w) (g w)]) :=
  both (neg (eq_poly hg (const_poly []))) (index_poly hf (tail_poly hg))

theorem on_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [on (f w) (g w)]) := headEq (drop_poly hf (amt (tail_poly hg))) hg

theorem node_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [validNode (f w) (g w)]) := by
  have a := tail_poly hg
  have b := skip a
  have c := skip b
  have test : PolyTime (fun w => [if (g w).headD false then
      on (f w) (skipLit (g w).tail) && on (f w) (skipLit (skipLit (g w).tail))
      else on (f w) (skipLit (g w).tail) || on (f w) (skipLit (skipLit (g w).tail))]) := by
    refine polyTime_congr (fun w => ?_) (cond_poly hg
      (both (on_poly hf b) (on_poly hf c)) (either (on_poly hf b) (on_poly hf c)))
    split <;> rfl
  exact both (both (both (both (neg (eq_poly hg (const_poly []))) (lit_poly hf a))
    (lit_poly hf b)) (lit_poly hf c)) (either (on_poly hf a) test)

variable {n : Nat}

theorem index_iff (x w : Word) : indexOK x w = true ↔
    ∃ i : Fin x.length, w = NCLWord.unary i.val ++ after w := by
  have a : amount w = ones (amount w).length := by simp [amount]
  simp only [indexOK,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,List.drop_eq_nil_iff,Nat.not_le]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨⟨_,e⟩,?_⟩
    rw [NCLWord.unary,List.append_assoc]
    exact h.trans (by rw [show List.replicate (amount w).length true = amount w from a.symm]; rfl)
  · rintro ⟨i,e⟩
    have h : amount w = ones i.val := by conv => lhs; rw [e,amount_unary]
    rw [h,ones_length]
    exact ⟨e.trans (by simp [NCLWord.unary,ones]),i.isLt⟩

theorem lit_iff (x : Fin n → Bool) (w : Word) : litOK (List.ofFn x) w = true ↔
    ∃ l : Lit (Fin n), w = NCLWord.literal l ++ skipLit w := by
  cases w with
  | nil => simp [litOK,NCLWord.literal]
  | cons b rest =>
    simp only [litOK,List.tail_cons,skipLit]
    constructor
    · rintro h
      have e : ∃ i : Fin (List.ofFn x).length, rest = NCLWord.unary i.val ++ after rest :=
        (index_iff _ _).mp (Bool.and_eq_true_iff.mp h).2
      obtain ⟨i,ei⟩ := e
      refine ⟨(⟨i.val,by simpa using i.isLt⟩,b),?_⟩
      exact congrArg (List.cons b) ei
    · rintro ⟨⟨i,u⟩,e⟩
      refine Bool.and_eq_true_iff.mpr ⟨by simp,(index_iff _ _).mpr ⟨⟨i.val,by simp⟩,?_⟩⟩
      exact (List.cons.inj e).2

theorem on_lit (x : Fin n → Bool) (l : Lit (Fin n)) (w : Word) :
    on (List.ofFn x) (NCLWord.literal l ++ w) = decide (x l.1 = l.2) := by
  simp [on,NCLWord.literal,List.head?_drop]

theorem lit_ok (x : Fin n → Bool) (l : Lit (Fin n)) (w : Word) :
    litOK (List.ofFn x) (NCLWord.literal l ++ w) = true :=
  (lit_iff x _).mpr ⟨l,by rw [skipLit_spec]⟩

theorem node_spec (x : Fin n → Bool) (v : Node (Fin n)) (w : Word) :
    validNode (List.ofFn x) (NCLWord.node v ++ w) = true ↔ 2 ≤ inflow x v := by
  cases v with
  | orNode a b c | andNode a b c =>
    simp only [NCLWord.node,List.cons_append,List.append_assoc,validNode,List.tail_cons,
      List.headD_cons,lit_ok,skipLit_spec,on_lit,inflow,incoming]
    by_cases ha : x a.1 = a.2 <;> by_cases hb : x b.1 = b.2 <;>
      by_cases hc : x c.1 = c.2 <;> simp [ha,hb,hc]

theorem parse_node (x : Fin n → Bool) {w : Word}
    (h : validNode (List.ofFn x) w = true) :
    ∃ v, w = NCLWord.node (n := n) v ++ skipNode w ∧ 2 ≤ inflow x v := by
  have hv := h
  cases w with
  | nil => simp [validNode] at h
  | cons i w =>
    simp only [validNode,List.tail_cons,Bool.and_eq_true,lit_iff x] at h
    obtain ⟨⟨⟨⟨_,⟨a,ea⟩⟩,⟨b,eb⟩⟩,⟨c,ec⟩⟩,_⟩ := h
    let v := if i then Node.andNode a b c else Node.orNode a b c
    have eq : i::w = NCLWord.node v ++ skipNode (i::w) := by
      have step := ea.trans (congrArg (NCLWord.literal a ++ ·)
        (eb.trans (congrArg (NCLWord.literal b ++ ·) ec)))
      cases i <;> simp only [v,NCLWord.node,skipNode,List.tail_cons,List.cons_append,
        List.append_assoc,Bool.false_eq_true,ite_false,ite_true] <;> exact congrArg _ step
    exact ⟨v,eq,(node_spec _ _ _).mp (by rw [← eq]; exact hv)⟩

def advance (p : Word) : Word :=
  let x := firstWord p
  let w := secondWord p
  if validNode x w && decide (p = pairWords x w) then pairWords x (skipNode w) else []

theorem advance_poly : PolyTime advance :=
  branch (both (node_poly firstWord_polyTime secondWord_polyTime)
      (eq_poly polyTime_id (pair_poly firstWord_polyTime secondWord_polyTime)))
    (pair_poly firstWord_polyTime (skipNode_poly.comp secondWord_polyTime)) (const_poly [])

theorem advance_bound (p : Word) : (advance p).length ≤ p.length := by
  dsimp [advance]
  split
  · rename_i h
    have e := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have l := congrArg List.length e
    have b := skipNode_bound (secondWord p)
    simp only [pairWords_length] at l ⊢
    omega
  simp

theorem run_empty (k : Nat) : iter advance k [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem run_nodes (x : Fin n → Bool) (k : Nat) (w : Word) :
    iter advance k (pairWords (List.ofFn x) w) = pairWords (List.ofFn x) [] ↔
      ∃ nodes : List (Node (Fin n)), nodes.length = k ∧
        w = nodes.flatMap NCLWord.node ∧ SingleCut.Marked.valid nodes x := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro h
      change pairWords _ w = pairWords _ [] at h
      have e := congrArg secondWord h
      simp only [secondWord_pair] at e
      exact ⟨[],rfl,e,by simp [SingleCut.Marked.valid]⟩
    · rintro ⟨vs,h,e,_⟩
      simp at h
      subst vs w
      rfl
  | succ k ih =>
    rw [iter_succ]
    have eq : advance (pairWords (List.ofFn x) w) =
        if validNode (List.ofFn x) w then pairWords (List.ofFn x) (skipNode w) else [] := by
      simp [advance]
    rw [eq]
    constructor
    · intro h
      split at h
      · rename_i ok
        obtain ⟨v,ev,hv⟩ := parse_node x ok
        obtain ⟨vs,hk,e,hs⟩ := (ih _).mp h
        exact ⟨v::vs,by simp [hk],by rw [List.flatMap_cons,← e,← ev],
          by simp only [SingleCut.Marked.valid,List.forall_mem_cons]; exact ⟨hv,hs⟩⟩
      · rw [run_empty] at h
        have e := congrArg List.length h
        simp [pairWords_length] at e
    · rintro ⟨vs,hk,rfl,hs⟩
      cases vs with
      | nil => contradiction
      | cons v vs =>
        have hv := (node_spec x v (vs.flatMap NCLWord.node)).mpr (hs v (by simp))
        rw [List.flatMap_cons,hv,ite_eq_left rfl,skipNode_spec]
        exact (ih _).mpr ⟨vs,Nat.succ.inj hk,rfl,fun v h => hs v (List.mem_cons_of_mem _ h)⟩

end Bridge.SourceSpace
