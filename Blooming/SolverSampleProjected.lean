import SolverSampleProjection
import SolverSampleCharts

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach

section
variable {r a : ℝ} {m i j n N : ℕ} {p : Profile}

theorem spot (d : Side) (s : SaddleMount.Pair.Small r) (u : |center i| ≤ 1/r)
    (w : |center j| ≤ 1/r) (cap : j < N) (f : Fits p) (b : Bool) :
    Spot d r N (point d r i j a p (atEnd p b)) := by
  refine ⟨sample_inside d s u w f b,?_,?_⟩
  · rw [along,longitudinal]
    have l : center j ≤ N := by unfold center; exact_mod_cast cap
    have c := SaddleMount.Pair.abs_prod (abs_of_pos (pow_pos s.pos 24)).le (f.endpoint b)
    linarith only [l,(abs_le.mp c).2,s.drop 24 0]
  cases d
  · exact level_bound s u w f b
  · simpa only [Side.base,point,expose,signed,neg_neg] using level_bound s u w f b

theorem projection {E : Type} [Fintype E] {b : ℕ} (G : Incidence E n)
    (S : Space r n) (T : Space r N) (d : Side) (h : i < n)
    (L : Strip b) (ok : ∀ k, Fits (L.profile k)) (w : ∀ k, L.station k < N)
    (len : m+1 = 2*b) :
    let C := G.track S (sign d)
    Projection (assemble G S d h L ok (fun k => bounds T (w k)) len) N r
      (C.line i) (C.time (front d i)) := by
  intro C
  have l := front_edge d i
  refine ⟨track_rail G S d h,times C (show front d i ≤ n by omega),
    vertex_eq C d S.toSmall h l,SaddleMount.GuardChord.tangent_bound S.toSmall (bounds S h),
    rfl,?_⟩
  intro j
  let x := Fin.cast len j
  exact spot (i:=i) d S.toSmall (bounds S h) (bounds T (w (cell x)))
    (w (cell x)) (ok (cell x)) (upper x)

end

variable {k : ℕ} {K : SingleCut.Instance k} {r d : ℝ}
    (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K))) (z : |d| ≤ 3)
    (i : A K) (j : B K)

theorem rowProjection :
    let C := leftChain (K:=K) S
    let k := (orderL K i).val
    Projection (rowChart S T z i) (Fintype.card (B K)) r (C.line k) (C.time k) :=
  projection (rows K) S T .left (orderL K i).isLt (rowStrip d i) (rowFits i z)
    (fun x => (orderR K (rowSite i x)).isLt) (rowLen i)

theorem colProjection :
    let C := rightChain (K:=K) T
    let k := (orderR K j).val
    Projection (colChart S T z j) (Fintype.card (A K)) r (C.line k) (C.time (k+1)) :=
  projection (cols K) T S .right (orderR K j).isLt (colStrip d j) (colFits j z)
    (fun x => (orderL K (colSite j x)).isLt) (colLen j)

#print axioms rowProjection
#print axioms colProjection

end TriangleTree.FanSample
