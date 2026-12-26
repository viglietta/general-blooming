import SolverTriangularSerialBoard
import SolverTriangularSerialReads

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

open Bridge
open Source.Marked (Edges Gates net)
open ForkRelay (owner Uses Link slot)
open ForkTransfer (E V)

structure Policy {n : ℕ} (I : SingleCut.Instance n) : Prop where
  pin : ∀ (j : Gates I) (i : Edges I) (h : (((net I).gate j).band i).isSome),
    (slot (net I) j i h).val =
      let k := (SerialTag.rank (⟨j,h⟩ : Uses (net I) i)).val
      if (net I).pos j i then k else Fintype.card (Uses (net I) i) + k
  wall : ∀ p : Bits I ⊕ Rows I, (index p).val = (SerialTag.blockRank p).val

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem leftStage (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, Bits (I x)} (a : Computes s (fun x => code (i x))) :
    Count s (fun x => (index (Sum.inl (β:=Rows (I x)) (i x))).val) :=
  ((innerBoard h).1.rank (i:=i) a).change fun x => congrArg Bridge.Emit.ones
    ((ord x).wall (.inl (i x))).symm

theorem rightStage (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Rows (I x)} (b : Computes s (fun x => code (j x))) :
    Count s (fun x => (index (Sum.inr (α:=Bits (I x)) (j x))).val) :=
  (Count.add (innerBoard h).1.card ((innerBoard h).2.rank (i:=j) b)).change
    fun x => congrArg Bridge.Emit.ones ((ord x).wall (.inr (j x))).symm

theorem ownerCode {v : ∀ x, E (I x)} (a : Computes s (fun x => code (v x))) :
    Computes s (fun x => code (owner (net (I x)) (v x))) := by
  apply ((a.map (tail_poly polyTime_id)).map
    ConvexUnfolding.SectionE.RegisteredPairMaps.firstWord_polyTime).change
  intro x
  cases v x <;> exact ConvexUnfolding.SectionE.RegisteredPairMaps.firstWord_pair _ _

theorem pinCode (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, Edges (I x)} {j : ∀ x, Gates (I x)}
    (a : Computes s (fun x => code (i x))) (b : Computes s (fun x => code (j x)))
    (live : ∀ x, (((net (I x)).gate (j x)).band (i x)).isSome) :
    Count s (fun x => (slot (net (I x)) (j x) (i x) (live x)).val) := by
  have l := uses h (i:=i) a
  have k := l.rank (i:=fun x => ⟨j x,live x⟩) b
  have t := contacts h (i:=i) a (j:=j) b (fun z => [(z.map Prod.fst).getD false])
  have u : Computes s (fun x => [(net (I x)).pos (j x) (i x)]) := by
    apply t.change
    intro x
    have c := live x
    dsimp only [contact]
    cases p : ((net (I x)).gate (j x)).band (i x) with
    | none => rw [p] at c; contradiction
    | some B => rfl
  apply (u.choose k (Count.add l.card k)).change
  intro x
  dsimp only
  rw [(ord x).pin]
  cases (net (I x)).pos (j x) (i x) <;> rfl

theorem copyCode (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, Edges (I x)} {j : ∀ x, Gates (I x)}
    (a : Computes s (fun x => code (i x))) (b : Computes s (fun x => code (j x))) :
    Computes s (fun x => code (ForkRelay.read (net (I x)) (j x) (i x))) := by
  let p := fun x => (((net (I x)).gate (j x)).band (i x)).isSome = true
  let r := fun y : Subtype p => y.val
  have z := Computes.source (fun y => s (r y))
  have u := pinCode (h.lift r z) (fun y => ord (r y)) (i:=fun y => i (r y))
    (j:=fun y => j (r y)) (a.lift r z) (b.lift r z) (fun y => y.property)
  obtain ⟨v,q,e⟩ := u
  have t := contacts h (i:=i) a (j:=j) b (fun d => [d.isSome])
  have yes := (Computes.const s [true]).cat (a.pair ((Computes.source s).map q))
  have no := (Computes.const s [false]).cat (a.pair (uses h (i:=i) a).card)
  apply (t.choose yes no).change
  intro x
  by_cases w : p x
  · have d := e ⟨x,w⟩
    change v (s x) = _ at d
    unfold p at w
    rw [ForkRelay.read,dite_eq_left w]
    simp only [contact,Option.isSome_map,List.headD_cons,w,ite_true,d]
    rfl
  · unfold p at w
    rw [ForkRelay.read,dite_eq_right w]
    simp only [contact,Option.isSome_map,List.headD_cons,w]
    rfl

#print axioms copyCode
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
