import SolverTriangularSerialSum

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {f g : Ω → Word}

theorem compare (h : Computes s f) (k : Computes s g) :
    Computes s (fun x => [decide (f x = g x)]) :=
  h.combine k (fun u v => [decide (u = v)]) eq_poly

theorem sameNat {a b : Ω → ℕ} (u : Count s a) (v : Count s b) :
    Computes s (fun x => [decide (a x = b x)]) := by
  apply (compare u v).change
  intro x
  have e : ones (a x) = ones (b x) ↔ a x = b x :=
    ⟨fun q => by simpa only [ones_length] using congrArg List.length q,congrArg ones⟩
  simp [e]

theorem Listed.same {A : Ω → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]
    (l : Listed s A) {i j : ∀ x, A x} (a : Computes s (fun x => code (i x)))
    (b : Computes s (fun x => code (j x))) :
    Computes s (fun x => [decide (i x = j x)]) := by
  apply (sameNat (l.tag id (Computes.source s) (i:=i) a)
    (l.tag id (Computes.source s) (i:=j) b)).change
  intro x
  simp [SerialTag.inj.eq_iff]

theorem dispatch {U : Type} [Layout U] [SerialTag U] {i : Ω → U}
    (l : Listed s (fun _ => U)) (a : Computes s (fun x => code (i x)))
    (F : Ω → U → Word) (h : ∀ j, Computes s (fun x => F x j)) :
    Computes s (fun x => F x (i x)) := by
  have aux (m : List U) : ∃ v, Computes s v ∧ ∀ x, i x ∈ m → v x = F x (i x) := by
    induction m with
    | nil => exact ⟨_,Computes.const s [],fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons j m ih =>
      obtain ⟨v,b,e⟩ := ih
      have t := l.same (i:=i) (j:=fun _ => j) a (Computes.const s _)
      refine ⟨_,t.choose (h j) b,?_⟩
      intro x u
      by_cases z : i x = j
      · simp [z,List.headD]
      · have d := e x ((List.mem_cons.mp u).resolve_left z)
        simp [z,d,List.headD]
  obtain ⟨_,b,e⟩ := aux (list U)
  exact b.change (fun x => e x (total _))

#print axioms dispatch
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
