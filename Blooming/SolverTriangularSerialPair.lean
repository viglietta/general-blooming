import SolverTriangularSerial
import SolverShellShiftRecords

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

open ConvexUnfolding.SectionI.Reg3 (encodeList_append)

variable {Ω : Type} {s : Ω → Word} {A : Ω → Type}
  [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]
  {B : ∀ x, A x → Type} [∀ x i, Layout (B x i)] [∀ x i, SerialTag (B x i)]

instance {U V : Type} [Layout U] [Layout V] : Layout (U × V) :=
  ⟨(list U).product (list V),fun p => pairWords (code p.1) (code p.2),
   (nodup U).product (nodup V),fun p => List.mem_product.mpr ⟨total p.1,total p.2⟩⟩

instance {U : Type} {V : U → Type} [Layout U] [∀ i, Layout (V i)] : Layout (Sigma V) :=
  ⟨(list U).sigma (fun i => list (V i)),fun p => pairWords (code p.1) (code p.2),
   (nodup U).sigma (fun _ => nodup _),by
     rintro ⟨i,j⟩
     exact List.mem_sigma.mpr ⟨total i,total j⟩⟩

theorem Listed.card [∀ x, Fintype (A x)] (a : Listed s A) :
    Count s (fun x => Fintype.card (A x)) := by
  apply (a.words.map size_poly).change
  intro x
  have e : (list (A x)).toFinset = Finset.univ := by ext; simp [total]
  rw [size_spec,List.length_map,← List.toFinset_card_of_nodup (nodup (A x)),e,Finset.card_univ]

private theorem pairs (a : Listed s A)
    (b : Listed (Computes.extend s (labels A)) (fun y => B y.1 y.2)) :
    Computes s (fun x => (list (A x)).flatMap fun i =>
      encodeList ((list (B x i)).map fun j => pairWords (code i) (code j))) := by
  apply Computes.many (c:=labels A) _ a.words
  let D := fun y : Sigma A => B y.1 y.2
  apply encodeMap (c:=labels D) _ b.words
  exact ((Computes.inner s (labels A)).weaken (labels D)).pair (Computes.inner _ _)

private theorem paired {Y : Type} {u : Y → Word} (p : Y → Ω)
    (a : Listed s A) (b : Listed (Computes.extend s (labels A)) (fun y => B y.1 y.2))
    (h : Computes u (fun y => s (p y))) (i : ∀ y, A (p y)) (j : ∀ y, B (p y) (i y))
    (z : Computes u (fun y => pairWords (code (i y)) (code (j y)))) :
    Count u (fun y => Nat.pair (SerialTag.tag (i y)) (SerialTag.tag (j y))) :=
  Count.pairNat (a.tag p h (i:=i) z.fst)
    (b.tag (fun y => ⟨p y,i y⟩) (h.pair z.fst) (i:=j) z.snd)

theorem Listed.sigma (a : Listed s A)
    (b : Listed (Computes.extend s (labels A)) (fun y => B y.1 y.2)) :
    Listed s (fun x => Sigma (B x)) := by
  constructor
  · apply (pairs (B:=B) a b).change
    intro x
    change _ = encodeList (((list (A x)).sigma (fun i => list (B x i))).map code)
    induction list (A x) with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.sigma_cons,List.map_append,encodeList_append,List.map_map,ih]
      rfl
  · exact paired (B:=B) Sigma.fst a b (Computes.outer s (labels (fun x => Sigma (B x))))
      (fun y => y.2.1) (fun y => y.2.2) (Computes.inner _ _)

theorem Listed.prod {C : Ω → Type} [∀ x, Layout (C x)] [∀ x, SerialTag (C x)]
    (a : Listed s A) (c : Listed s C) : Listed s (fun x => A x × C x) := by
  have b := c.lift Sigma.fst (Computes.outer s (labels A))
  constructor
  · apply (pairs (B:=fun x _ => C x) a b).change
    intro x
    change _ = encodeList ((list (A x) ×ˢ list (C x)).map code)
    induction list (A x) with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.product_cons,List.map_append,encodeList_append,List.map_map,ih]
      rfl
  · exact paired (B:=fun x _ => C x) Sigma.fst a b
      (Computes.outer s (labels (fun x => A x × C x)))
      (fun y => y.2.1) (fun y => y.2.2) (Computes.inner _ _)

#print axioms Listed.sigma
#print axioms Listed.prod
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
