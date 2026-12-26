import SolverShellShiftStation
import SolverShellShiftGuard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerSpine
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 350000

structure FormData {Ω : Type} (s : Ω → Word) (f : Ω → Form) : Prop where
  a : Scalar s (fun x => (f x).a)
  b : Scalar s (fun x => (f x).b)
  c : Scalar s (fun x => (f x).c)

structure ChainData {Ω : Type} (s : Ω → Word) (f : Ω → Chain) : Prop where
  len : Count s (fun x => (f x).n)
  width : Scalar s (fun x => (f x).w)
  entry : ∀ i : Ω → ℕ, Count s i → Scalar s (fun x => (f x).I (i x))
  gradient : ∀ i : Ω → ℕ, Count s i → Scalar s (fun x => slope (f x).I (i x))
  difference : ∀ i : Ω → ℕ, Count s i → Scalar s (fun x => step (f x).I (i x))

variable {Ω : Type} {s : Ω → Word} {C D : Ω → Chain} {F G : Ω → Form}
  {n i q : Ω → ℕ} {r a : Ω → ℝ}

theorem FormData.swap (h : FormData s F) : FormData s (fun x => (F x).swap) :=
  ⟨h.b,h.a,h.c⟩

theorem FormData.rev (h : FormData s F) : FormData s (fun x => (F x).rev) :=
  ⟨h.a.neg,h.b.neg,h.c.neg⟩

theorem Scalar.branch {f g : Ω → ℝ} {P : Ω → Prop} [DecidablePred P]
    (h : Computes s (fun x => [decide (P x)])) (u : Scalar s f) (v : Scalar s g) :
    Scalar s (fun x => if P x then f x else g x) :=
  (Scalar.choose h u v).change fun _ => by simp [List.headD]

theorem FormData.branch {P : Ω → Prop} [DecidablePred P]
    (h : Computes s (fun x => [decide (P x)])) (u : FormData s F) (v : FormData s G) :
    FormData s (fun x => if P x then F x else G x) := by
  constructor
  · exact (Scalar.branch h u.a v.a).change fun x => by split <;> rfl
  · exact (Scalar.branch h u.b v.b).change fun x => by split <;> rfl
  · exact (Scalar.branch h u.c v.c).change fun x => by split <;> rfl

namespace ChainData

theorem actual (S : ∀ x, Space (r x) (n x)) (hn : ∀ x, 0 < n x)
    (sg : ∀ x, a x * a x = 1) (u : Scalar s r) (v : Scalar s a) (w : Count s n) :
    ChainData s (fun x => (S x).chain (hn x) (sg x)) :=
  ⟨Count.sub w (Count.const s 1),u.pow 40,fun _ => Scalar.aim u v,
   fun _ => Scalar.cumulative u v,fun _ => Scalar.increment u v⟩

theorem reach (h : ChainData s C) : Scalar s (fun x => (C x).T) :=
  (Scalar.one s).div h.width

theorem low (h : ChainData s C) : Scalar s (fun x => (C x).lo 0) :=
  (Scalar.station (Count.const s 0)).sub (h.width.div (Scalar.numeral s 2))

theorem high (h : ChainData s C) (t : Count s i) : Scalar s (fun x => (C x).hi (i x)) :=
  (Scalar.station t).add (h.width.div (Scalar.numeral s 2))

theorem first (h : ChainData s C) : Scalar s (fun x => (C x).start) :=
  (h.entry _ (Count.const s 0)).neg.div h.reach

theorem span (h : ChainData s C) : Scalar s (fun x => (C x).span) :=
  h.low.sub h.first

theorem adjustment (h : ChainData s C) (t : Count s i) :
    Scalar s (fun x => (C x).adjust (i x)) := by
  have u := (h.difference i t).mul ((Scalar.spacing t).sub h.width)
  exact (((Scalar.one s).div (Scalar.numeral s 2)).add (u.div (Scalar.numeral s 4))).div
    (Scalar.midpoint t)

theorem finish (h : ChainData s C) : Scalar s (fun x => (C x).finish) :=
  (h.entry _ h.len).sub ((h.gradient _ h.len).mul (h.high h.len))

theorem rise (h : ChainData s C) : Scalar s (fun x => (C x).rise) := by
  have u := (Scalar.numeral s 4).div (Scalar.numeral s 5)
  have v := (Scalar.numeral s 9).div (Scalar.numeral s 10)
  exact (h.finish.add (u.mul h.reach)).div ((h.high h.len).sub v)

end ChainData
#print axioms ChainData.rise
#print axioms FormData.branch
end FreeNet.Distributed.Twelve.ShellScale.Code
