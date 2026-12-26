import SolverPairedAdvance

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Rim
open Complexity SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {μ : Ω → ℝ}
  {ι : Ω → Type} {R : ∀ x, Blueprint (ι x)} {i j : ∀ x, ι x}
  {k : ∀ x, ((R x).panel (i x)).Edge}

def Weights (s : Ω → Word) (R : ∀ x, Blueprint (ι x)) (i : ∀ x, ι x)
    (k : ∀ x, ((R x).panel (i x)).Edge) :=
  ∀ b, Scalar s (fun x => weight (R x) (i x) (k x) b)

theorem Weights.hub (s : Ω → Word) (R : ∀ x, Blueprint (ι x))
    (e : ∀ x, ((R x).panel (R x).hub).Edge) :
    Weights s R (fun x => (R x).hub) e := by
  intro b
  exact (Scalar.zero s).change (fun x => (ite_eq_right (root_none (R x) (e x) b)).symm)

theorem Weights.origin (w : Weights s R i k) (d : Scalar s μ) :
    Scalar s (fun x => initial (R x) (μ x) (i x) (k x)) :=
  (((Scalar.one s).sub (w false)).sub (w true)).mul (d.pow 10)

theorem Weights.free (w : Weights s R i k) (d : Scalar s μ)
    (u : VectorData s (fun x => memory (R x) (μ x) (i x)))
    (e : ∀ x, (R x).hinge (i x) (k x) = none) :
    Scalar s (fun x => (R x).value (μ x) (i x) (k x)) :=
  ((((w false).mul u.fst).add ((w true).mul u.snd)).add (w.origin d)).change
    (fun x => restore (R x) (μ x) (i x) (k x) (e x))

theorem hinged (t : Angle s (fun x => ((R x).joint (j x)).start)) (d : Scalar s μ)
    (e : ∀ x, (R x).hinge (i x) (k x) = some (j x)) :
    Scalar s (fun x => (R x).value (μ x) (i x) (k x)) :=
  (t.inset_read ((d.pow 10).pow 2)).neg.change fun x => by rw [Blueprint.value,e]; rfl

theorem block_data {a b c : Ω → ℝ} (u : Scalar s a) (v : Scalar s b) (w : Scalar s c)
    (d : Fin 4) : Scalar s (fun x => block (a x) (b x) (c x) d) := by
  by_cases p : d = 0
  · exact u.change (fun _ => by simp [block,p])
  by_cases q : d = 1
  · exact v.change (fun _ => by simp [block,q])
  by_cases h : d = 2
  · exact (Scalar.zero s).change (fun _ => by simp [block,h])
  exact w.change (fun _ => by simp [block,p,q,h])

variable (e : ∀ x, (R x).edge (i x) (j x))
  (w : ∀ b, Weights s R i (fun x => ((R x).pair _ _ (e x)).near b))
  (u : ∀ b, Transfer s (fun x => ((R x).pair _ _ (e x)).transmit b))
  (d : Scalar s μ)
include w u d

theorem row_data (b : Bool) (c : Fin 4) :
    Scalar s (fun x => row (R x) (μ x) (e x) b c) := by
  have a := (u b).multiplier
  exact block_data (a.mul (w b false)) (a.mul (w b true))
    ((a.mul ((w b).origin d)).add ((u b).translation d)) c

theorem advance_data (a b : Fin 4) :
    Scalar s (fun x => advance (R x) (μ x) (j x) a b) := by
  by_cases p : a = 0
  · exact (row_data e w u d false b).change fun x =>
      by rw [advance_edge _ _ (e x)]; simp [update,p]
  by_cases q : a = 1
  · exact (row_data e w u d true b).change fun x =>
      by rw [advance_edge _ _ (e x)]; simp [update,q]
  exact (Scalar.zero s).change fun x =>
    by rw [advance_edge _ _ (e x)]; simp [update,p,q]

#print axioms Weights.free
#print axioms hinged
#print axioms advance_data
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Rim
