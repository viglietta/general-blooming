import IntegerTrianglePrices
import SolverFanBridgeScale
noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
open Book.Jacket.Repaired
open Blade.Joint (Corner)
open Comparisons Comparisons.Wing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 360000

variable {k : ℕ} {J : SingleCut.Instance k} {m : ℝ}

def Retains (C : Casing J m) (ε : ℝ) : Prop :=
  ∀ q : Casing.Site J → Point, (∀ i, dist (q i) (C.position i) ≤ ε) →
    Deform.BoundsBall (Deform.mesh (Repaired.complex J) q) ∧
    (∃ t > 0, Deform.Gap (Repaired.complex J) q t) ∧
    ∃ b : Reader.Rows (disk J) (q ∘ Casing.sew J) (triangles J q),
      (∃ η > 0, Deform.Gap (Set.range (repairedNet J).corners) (landing b) η) ∧
      (J.canReverse → ∀ rule keep, ExplicitFile.feasible
        (Output.data (triangles J q) (Address.terminal b.linkage (triangles J q))) rule keep)

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
variable {μ M c d : X → ℝ} (C : ∀ x, Casing (I x) (μ x))

include h ord

theorem repaired_safe (a : OnSites s (fun x => (C x).position)) (b : ∀ x, (C x).Closed)
    (u : Scalar s M) (v : Scalar s c) (m : Scalar s d)
    (cp : ∀ x, 0 < c x) (dp : ∀ x, 0 < d x)
    (path : ∀ x, Nonempty (Repaired.Route (C x) (M x) (c x) (d x))) :
    Safe s (fun x => Retains (C x)) := by
  obtain ⟨g,w,k⟩ := repaired_gap h ord C a b
  have r := fun x => Repaired.nominal_rows (I x) (C x) (b x)
  have j := motion_scale (K:=fun x => Repaired.complex (I x))
    (P:=fun x => repairedNet (I x)) (sew:=fun x => Casing.sew (I x))
    (g:=fun x => triangles (I x) (C x).position) (r:=fun x => (C x).position)
    (skin_list h ord) (site_list h ord) (repaired_material h ord a)
    (fun x => (r x).proper) a (fun x => repaired_cover (I x)) w k u v m cp dp
  have t := Safe.cap (w.div (Scalar.numeral s 4)) (fun x => div_pos (k x).1 (by norm_num))
  apply (t.and j).imp
  rintro x δ _ ⟨d,z⟩ q near
  have l (i) := (near i).trans d
  have qgap := (k x).2.survives l
  have qpos := half_pos (k x).1
  have y := source_rows (I x) qpos qgap
  obtain ⟨_,_,_,_,z₁,z₂⟩ := z q near
  obtain ⟨R⟩ := path x
  exact ⟨(k x).2.ball l (nominal_ball (I x) (C x) (b x)),⟨_,qpos,qgap⟩,y,
    Repaired.positive y (b x) R z₁ z₂⟩

open Crossing.Canonical (parameter board)
open Book.Jacket.Grid

def selectedCase {k : ℕ} (J : SingleCut.Instance k) {μ : ℝ} (f : (charted J).model.Fits μ) :=
  (charted J).model.wrap f

theorem charted_budget (z : Scalar s μ) (f : ∀ x, (charted (I x)).model.Fits (μ x))
    (y : ∀ x, (charted (I x)).Free (μ x) ∧ (selectedCase (I x) (f x)).Closed ∧
      μ x ≤ parameter (I x)^200 / 1000) :
    Safe s (fun x => Retains (selectedCase (I x) (f x))) := by
  let A := fun x => selectedCase (I x) (f x)
  have p := charted_production h ord
  have a : OnSites s (fun x => (A x).position) := p.template.position h z f
  have b : ∀ x, (A x).Closed := fun x => (y x).2.1
  obtain ⟨R,l,sr⟩ := jacket_extent A h ord a
  obtain ⟨g,w,sg⟩ := jacket_gap A h ord a b
  have q := read_factor h ord l w
  refine repaired_safe h ord A a b (Gauge.speed_read s) ((Gauge.rate_read z l w).div q)
    ((endPrice_read z l w).div q)
    (fun x => div_pos (Gauge.positive (f x).seam.small (sr x).1 (sg x).1)
      (rate_pos (I x) (sr x).1 (sg x).1))
    (fun x => div_pos (endPrice_positive (f x).seam.small (sr x).1 (sg x).1)
      (rate_pos (I x) (sr x).1 (sg x).1)) ?_
  intro x
  let U := charted (I x)
  have t : U.ready.Axial U.model (parameter (I x)^200) :=
    U.axial rfl (Crossing.row_mass U.S (board (I x))) (Clear.finish U.S U.T) Real.pi
  exact Repaired.passage U (f x) (y x).1 (Source.room_for_turn (f x).seam.small (y x).2.2)
    t (sr x).1 (sg x).1 (sr x).2 (sg x).2

#print axioms repaired_safe
#print axioms charted_budget
end TriangleTree.SmallTest
end
