import SolverTriangularSerialPair

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

open ConvexUnfolding.SectionI.Reg3 (encodeList_append)

instance {U V : Type} [Layout U] [Layout V] : Layout (U ⊕ V) where
  all := (list U).map Sum.inl ++ (list V).map Sum.inr
  word := Sum.elim (fun i => false :: code i) (fun j => true :: code j)
  unique := by
    refine List.nodup_append'.mpr ⟨(nodup _).map Sum.inl_injective,
      (nodup _).map Sum.inr_injective,?_⟩
    intro i h g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp at g
  cover := by
    rintro (i|j) <;> simp [total]

variable {Ω : Type} {s : Ω → Word} {A B : Ω → Type}
  [∀ x, Layout (A x)] [∀ x, Layout (B x)]

theorem readSum {v : ∀ x, A x ⊕ B x} (h : Computes s (fun x => code (v x)))
    (f : ∀ x, A x ⊕ B x → Word)
    (a : Computes (Computes.extend s (labels A)) (fun y => f y.1 (.inl y.2)))
    (b : Computes (Computes.extend s (labels B)) (fun y => f y.1 (.inr y.2))) :
    Computes s (fun x => f x (v x)) := by
  obtain ⟨l,p,e⟩ := a
  obtain ⟨r,q,d⟩ := b
  have t := (Computes.source s).pair (h.map (tail_poly polyTime_id))
  apply (h.choose (t.map q) (t.map p)).change
  intro x
  cases v x with
  | inl i => exact e ⟨x,i⟩
  | inr j => exact d ⟨x,j⟩

variable [∀ x, SerialTag (A x)] [∀ x, SerialTag (B x)]

theorem Listed.sum (a : Listed s A) (b : Listed s B) : Listed s (fun x => A x ⊕ B x) := by
  constructor
  · have u := encodeMap (c:=labels A) (l:=fun x => list (A x))
      (fun _ i => false :: code i) a.words
      ((Computes.const _ [false]).cat (Computes.inner s _))
    have w := encodeMap (c:=labels B) (l:=fun x => list (B x))
      (fun _ i => true :: code i) b.words
      ((Computes.const _ [true]).cat (Computes.inner s _))
    apply (u.cat w).change
    intro x
    change _ = encodeList (((list (A x)).map Sum.inl ++ (list (B x)).map Sum.inr).map code)
    rw [List.map_append,encodeList_append,List.map_map,List.map_map]
    rfl
  · let C := fun x => A x ⊕ B x
    let p := fun y : Sigma C => y.1
    have hs := Computes.outer s (labels C)
    exact readSum (A:=fun y => A (p y)) (B:=fun y => B (p y))
      (v:=fun y => y.2) (Computes.inner s (labels C)) (fun _ i => ones (SerialTag.tag i))
      (Count.mul (Count.const _ 2) (a.lift p hs).tags)
      (Count.add (Count.mul (Count.const _ 2) (b.lift p hs).tags) (Count.const _ 1))

#print axioms Listed.sum
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
