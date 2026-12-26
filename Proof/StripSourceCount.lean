import StripSourceStationTime

namespace PairedInteger.SourceCount
open Complexity ConvexUnfolding FreeNet FreeNet.Source FreeNet.Source.Wire FreeNet.Source.Marked
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

def arity (w : Word) : ℕ := if w.headD false then 3 else if w.tail.headD false then 1 else 0

theorem arity_spec {X : Type} (f : X → Word) (g : Gate X) (h : g.simple) :
    arity (encodeGate f g) = g.support.ncard := by
  classical
  cases g with
  | idle => simp [arity,encodeGate,Gate.support,Gate.band]
  | unary x => simp [arity,encodeGate,Gate.support_unary]
  | both a b c =>
    have e : (Gate.both a b c).support = {a,b,c} := by
      ext i
      simp only [Gate.support,Set.mem_ofPred_eq,Gate.band,Set.mem_insert_iff,Set.mem_singleton_iff]
      split_ifs <;> grind
    obtain ⟨u,v,w⟩ := h
    simp [arity,encodeGate,e,Set.ncard_insert_of_notMem,u,v,w]
  | any a b c =>
    have e : (Gate.any a b c).support = {a,b,c} := by
      ext i
      simp only [Gate.support,Set.mem_ofPred_eq,Gate.band,Set.mem_insert_iff,Set.mem_singleton_iff]
      split_ifs <;> grind
    obtain ⟨u,v,w⟩ := h
    simp [arity,encodeGate,e,Set.ncard_insert_of_notMem,u,v,w]

theorem list_count {A : Type} [Fintype A] (l : List A) (f : A → ℕ)
    (h : l.Nodup) (cover : ∀ i, i ∈ l) :
    (l.flatMap (fun i => ones (f i))).length = ∑ i, f i := by
  classical
  have aux (u : List A) (hu : u.Nodup) :
      (u.flatMap (fun i => ones (f i))).length = ∑ i ∈ u.toFinset, f i := by
    induction u with
    | nil => simp
    | cons a u ih =>
      have t := List.nodup_cons.mp hu
      simp [ih t.2,Finset.sum_insert,t.1]
  have e : l.toFinset = Finset.univ := by ext i; simp [cover i]
  rw [aux l h,e]

variable {n : ℕ}

noncomputable def counts (I : SingleCut.Instance n) (j : Clauses I) :=
  tests.flatMap (fun t => ones (arity (gateSpec I j t)))

theorem total (I : SingleCut.Instance n) :
    ((List.finRange I.problem.cnf.length).flatMap (counts I)).length =
      CompactRelay.occurrences (net I) := by
  have e (j : Clauses I) :
      (counts I j).length = ∑ t, ((net I).gate (j,t)).support.ncard := by
    unfold counts
    simp only [gateSpec,arity_spec _ _ (gates I _)]
    exact list_count tests _ tests_unique tests_cover
  have q (j : Clauses I) : counts I j = ones (counts I j).length := by
    unfold counts
    generalize tests = l
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.flatMap_cons,List.length_append,Bridge.Emit.ones_length,ones,ones,List.replicate_add]
      exact congrArg _ ih
  rw [CompactRelay.by_gate,Fintype.sum_prod_type]
  rw [show counts I = (fun j => ones (∑ t, ((net I).gate (j,t)).support.ncard)) by
    funext j; exact (q j).trans (congrArg ones (e j))]
  exact list_count _ _ (List.nodup_finRange _) (fun j => List.mem_finRange j)

variable {X : Type} {s : X → Word} {w : X → Word} {m : X → ℕ}
  {I : ∀ x, SingleCut.Instance (m x)}

theorem arity_time (h : Computes s w) : Tally s (fun x => arity (w x)) := by
  apply (h.choose (Tally.const s 3)
    ((h.map (Bridge.Emit.tail_poly polyTime_id)).choose (Tally.const s 1) (Tally.const s 0))).change
  intro x
  simp only [arity,apply_ite ones]

theorem block_time {j : ∀ x, Clauses (I x)} (h : Computes s (fun x => blockSpec (I x) (j x))) :
    Computes s (fun x => counts (I x) (j x)) := by
  let f := fun x => gateSpec (I x) (j x)
  exact Computes.many (c:=f) (l:=fun _ => tests) (fun x i => ones (arity (f x i)))
    h.snd (arity_time (Computes.inner s f))

theorem flattened_time (h : Computes s (fun x => wiring (I x))) :
    Computes s (fun x => (List.finRange (I x).problem.cnf.length).flatMap (counts (I x))) := by
  let c := fun x => blockSpec (I x)
  let y := Computes.extend s c
  have t : Computes y (fun z => counts (I z.1) z.2) :=
    block_time (s:=y) (m:=fun z => m z.1) (I:=fun z => I z.1)
      (j:=fun z => z.2) (Computes.inner s c)
  exact Computes.many (s:=s) (c:=c) (l:=fun x => List.finRange (I x).problem.cnf.length)
    (fun x => counts (I x)) h.snd t

theorem occurrences_time (h : Computes s (fun x => wiring (I x))) :
    Tally s (fun x => CompactRelay.occurrences (net (I x))) := by
  have e : (fun x => CompactRelay.occurrences (net (I x))) =
      (fun x => ((List.finRange (I x).problem.cnf.length).flatMap (counts (I x))).length) :=
    funext (fun x => (total (I x)).symm)
  rw [e]
  exact Tally.length (flattened_time h)

theorem size_formula (I : SingleCut.Instance n) :
    let v := I.problem.variables.length
    let g := I.problem.cnf.length
    let t := CompactRelay.occurrences (net I)
    Distributed.Twelve.size I = 40 + max (v+g*6+4*t) (g*10+2*t) := by
  have p : I.problem.variables.length = n+2 := by
    simp [SingleCut.Instance.problem,SingleCut.Instance.vars]
  change 40 + max (Fintype.card (CompactRelay.Edge (net I)))
    (Fintype.card (Gates I ⊕ CompactRelay.Link (net I))) = _
  rw [CompactRelay.bit_cost,Fintype.card_sum (α:=Gates I),CompactRelay.link_cost,edges_card,gates_card,p]

theorem size_time (h : Computes s (fun x => wiring (I x))) :
    Tally s (fun x => Distributed.Twelve.size (I x)) := by
  have a : Tally s (fun x => (I x).problem.variables.length) := by
    apply (h.fst.map Bridge.Emit.size_poly).change
    intro x
    rw [Bridge.Emit.size_spec,List.length_map]
  have b : Tally s (fun x => (I x).problem.cnf.length) := by
    apply (h.snd.map Bridge.Emit.size_poly).change
    intro x
    rw [Bridge.Emit.size_spec,List.length_map,List.length_finRange]
  have t := occurrences_time h
  have l := (a.add (b.mul (Tally.const s 6))).add ((Tally.const s 4).mul t)
  have r := (b.mul (Tally.const s 10)).add ((Tally.const s 2).mul t)
  apply ((Tally.const s 40).add (l.when_lt r r l)).change
  intro x
  dsimp only
  rw [size_formula]
  simp only [max_def]
  congr 2
  split_ifs <;> omega

#print axioms occurrences_time
#print axioms size_time
end PairedInteger.SourceCount
