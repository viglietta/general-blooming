import SolverSampleLayoutCore

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

open FanSample.Junction (countAt image)
variable {m j N : ℕ} {E : Type} [Fintype E]
    (G : Incidence E m) (U : Space r m) (W : Space r N)
    (d : Side) (h : i < m)
    {f : ℕ} (L : FanSample.Strip f) (ok : ∀ k, Fits (L.profile k))
    (cap : ∀ k, L.station k < N) (len : j+1 = 2*f)

theorem central_sample (k : Fin (j+1)) (x : ℝ) :
    let C := assemble G U d h L ok (fun y => bounds W (cap y)) len
    let P := image G U d i x (C.sample k)
    |d.Y P| ≤ reach r/100 ∧ Cone d (vertex (G.track U (sign d)) d r m) P := by
  intro C P
  have a := C.core_sample k
  have b := core_body G U W d h L ok cap len a
  have q := Chart.core_plane a
  have u : Junction.Surface (G.track U (sign d)) d r i (C.sample k) := by
    refine ⟨q,0,(G.track U (sign d)).time i,C.sample k,le_rfl,zero_le_one,le_rfl,
      ((G.track U (sign d)).increasing (Nat.lt_succ_self i) h).le,q,b,?_⟩
    ext <;> simp [SaddleKin.sm,SaddleKin.add]
  exact ⟨center_limit d U.toSmall (Junction.core_limits G U d h q b x).1,
    blade_cone G U d h u x⟩

variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) (w : |δ| ≤ 3)

theorem row_sample (k : A I) (x : ℝ) (u : Fin (rowTurns k+1)) :
    reach r/4 ≤ depth (footL I S) (footR I T)
      (leftAt S k x ((rowChart S T w k).sample u)) := by
  have a := central_sample (rows I) S T .left (orderL I k).isLt
    (rowStrip δ k) (rowFits k w) (fun y => (orderR I (rowSite k y)).isLt) (rowLen k) u x
  exact central_gap (binding I S T) (centralL (binding I S T) a.2 a.1)

theorem col_sample (k : B I) (x : ℝ) (u : Fin (colTurns k+1)) :
    reach r/4 ≤ depth (footL I S) (footR I T)
      (rightAt T k x ((colChart S T w k).sample u)) := by
  have a := central_sample (cols I) T S .right (orderR I k).isLt
    (colStrip δ k) (colFits k w) (fun y => (orderL I (colSite k y)).isLt) (colLen k) u x
  exact central_gap (binding I S T) (centralR (binding I S T) a.2 a.1)

#print axioms row_sample
#print axioms col_sample
end Axis
end Layout
end TriangleTree.Book.Clear.Order
