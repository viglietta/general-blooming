import SolverTriangularSerialWingRank

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Serial (Listed Layout labels list code nodup total)
variable {D : Type} [Fintype D] {m : ℕ} (e : D ↪ Fin m)

@[instance_reducible] def key : SerialTag D := ⟨fun i => (e i).val,fun _ _ h => e.injective (Fin.ext h)⟩

def compress : D ≃ Fin (Fintype.card D) :=
  @SerialTag.order D _ (key e)

theorem compress_lt {u v : D} : compress e u < compress e v ↔ e u < e v := by
  have less {a b : D} (h : e a < e b) : compress e a < compress e b :=
    @SerialTag.lower_lt D _ (key e) a b h
  refine ⟨fun p => ?_,less⟩
  rcases lt_trichotomy (e u) (e v) with h|h|h
  · exact h
  · exact (p.ne (congrArg (compress e) (e.injective h))).elim
  · exact (p.not_ge (less h).le).elim

variable {Ω : Type} {s : Ω → Word} {Y : Ω → Type} [∀ x, Layout (Y x)]
    [∀ x, Fintype (Y x)] [∀ x, SerialTag (Y x)] {d : Ω → ℕ}
    (l : Listed s Y) (f : ∀ x, Y x ↪ Fin (d x))
    (a : Count (Computes.extend s (labels Y)) (fun y => (f y.1 y.2).val))

include l a

theorem compress_read {i : ∀ x, Y x} (u : Computes s (fun x => code (i x))) :
    Count s (fun x => (compress (f x) (i x)).val) := by
  have w := l.words
  let Z : ∀ x, SerialTag (Y x) := fun x => key (f x)
  have b := @Listed.mk Ω s Y _ Z w a
  exact @Listed.rank Ω s Y _ Z b _ i u

theorem decompress_read {i : ∀ x, Y x} (u : Count s (fun x => (compress (f x) (i x)).val)) :
    Computes s (fun x => code (i x)) := by
  apply recover l i
  have c := Computes.outer s (labels Y)
  let Z := fun y : Sigma Y => Y y.1
  have h := a.lift (fun z : Sigma Z => ⟨z.1.1,z.2⟩)
    ((c.weaken (labels Z)).pair (Computes.inner _ (labels Z)))
  have r := compress_read (l.lift Sigma.fst c) (fun y => f y.1) h
    (i:=fun y => y.2) (Computes.inner s (labels Y))
  apply (Flag.eq r (u.weaken (labels Y))).iff
  intro y
  exact ⟨fun q => (compress (f y.1)).injective (Fin.ext q),
    fun q => congrArg (fun v => (compress (f y.1) v).val) q⟩

#print axioms compress_lt
#print axioms decompress_read

end TriangleTree.Comparisons.Wing
