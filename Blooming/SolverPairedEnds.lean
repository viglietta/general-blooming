import SolverPairedResolve
import SolverPairedVertices
import SolverPairedWeight

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open DividerSpine (Sheet)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {p q : Ω → Point}

theorem square_data (a : Spatial s p) (b : Spatial s q) :
    Scalar s (fun x => sqDist (p x) (q x)) :=
  (((a.fst.sub b.fst).pow 2).add ((a.snd.sub b.snd).pow 2)).add ((a.thd.sub b.thd).pow 2)

variable {P Q : Ω → Original} {J : Ω → Joint}
  (K : ∀ x, (P x).Pair (Q x) (J x))

theorem end_read (b : Bool)
    (a : Spatial s (fun x => (P x).corner (K x).i b))
    (u : ∀ c, Spatial s (fun x => (Q x).corner (K x).j c)) :
    Scalar s (fun x => if (K x).ends b then 1 else 0) := by
  apply ((square_data (u false) a).div (square_data (u false) (u true))).change
  intro x
  have d : sqDist ((Q x).corner (K x).j false) ((Q x).corner (K x).j true) ≠ 0 :=
    fun e => Matched.corner_ne _ _ (Placement.dist_zero e)
  rw [(K x).matching]
  cases (K x).ends b
  · simp [sqDist]
  · exact div_self d

variable {A : Ω → Sheet} {v : ∀ x, (A x).outline.Vertex}
  {k : ∀ x, (A x).original.Edge} {b : Ω → Bool}

theorem Resolve.angled (a : Read s A v k)
    (c : ChartData s (fun x => (A x).chart))
    (h : ShapeData s (fun x => (A x).outline) v)
    (t : Scalar s (fun x => if b x then 1 else 0)) :
    Resolve s A v (fun x => (A x).original.angle (k x) (b x)) := by
  intro g u
  have l := Resolve.adjacent a c h false g u
  have r := Resolve.adjacent a c h true g u
  apply (l.add (t.mul (r.sub l))).change
  intro x
  cases e : b x <;> simp [e]

theorem Rim.weights_edge {ι : Ω → Type} {R : ∀ x, Blueprint (ι x)} {i j : ∀ x, ι x}
    (h : ∀ x, (R x).edge (i x) (j x))
    {u : ∀ x, ((R x).panel (j x)).Edge} (v : ∀ x, ((R x).panel (j x)).Edge → (A x).original.Edge)
    (hv : ∀ x, Function.Injective (v x)) {o : ∀ x, (A x).outline.Vertex}
    (a : Resolve s A o (fun x => v x (u x)))
    (b : ∀ c, Resolve s A o (fun x => v x (((R x).pair _ _ (h x)).far c))) :
    Weights s R j u := by
  intro c
  apply ((b c).same a).change
  intro x
  simp only [weight,edge_iff _ (h x),(hv x).eq_iff]

#print axioms end_read
#print axioms Resolve.angled
#print axioms Rim.weights_edge
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
