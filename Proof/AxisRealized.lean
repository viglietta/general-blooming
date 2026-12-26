import AxisInverse
import AxisSolid
import IntegerTriangleUniform

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Growth Growth.Cover Output Casing CutBook AxisChart
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

open TriangleTree.Deform


open Blade.Joint (Corner)
open Development


open TriangleTree.SmallTest

open SaddleMount.ExplicitNormal (V)
variable {μ ε d : ℝ} (fit : (ref I).model.Fits μ)

def Realized (Q : Points I) : Prop :=
  let q := locatedAt I Q
  ∃ b : Reader.Rows (disk I) (q ∘ Casing.sew I) (triangles I q),
    let F := Output.data (triangles I q) (Address.terminal b.linkage (triangles I q))
    Repaired.spaced b ∧ Drawing.Endpoints F ∧
      ∀ rule keep, ExplicitFile.feasible F rule keep ↔ I.canReverse

theorem actual_motion {Q : Points I}
    (a : ((ref I).model.wrap fit).Closed)
    (yes : Retains ((ref I).model.wrap fit) ε)
    (hd : 0 < d) (g : Gap (Repaired.complex I) ((ref I).model.wrap fit).position d)
    (near : ∀ i, dist (locatedAt I Q i) (((ref I).model.wrap fit).position i) ≤
      min ε (min ((Crossing.Canonical.parameter I)^100/2) (d/4)))
    (general : General (locatedAt I Q))
    (stay : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W) : Realized I Q := by
  obtain ⟨b,v,p,h⟩ := retained_endpoints yes general (fun i => (near i).trans (min_le_left _ _))
  refine ⟨b,v,p,fun rule keep => ⟨?_,fun x => h x rule keep⟩⟩
  rintro ⟨motion,_⟩
  exact impossible I fit a hd g (fun i => (near i).trans (min_le_right _ _))
    general stay b rule motion

theorem combine {ρ : ℝ} {a b : SaddleKin.V} (D : AxisChart.Data ρ a b)
    {p : Casing.Site I → Point} {ε η : ℝ} (le : η ≤ ε)
    (t : ∃ (Q : Points I) (n : Skin I → V), Prepared I D p η Q n)
    (k : ∀ Q : Points I, (∀ i, dist ((backward D ∘ (SaddleMount.EffectivePlane.lift ∘ Q)) i) (p i) ≤ η) →
      General ((backward D ∘ (SaddleMount.EffectivePlane.lift ∘ Q))) → (∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W) →
      Realized I Q) :
    ∃ (Q : Points I) (n : Skin I → V), Prepared I D p ε Q n ∧ Realized I Q := by
  obtain ⟨Q,n,u,v,w,z⟩ := t
  exact ⟨Q,n,⟨fun i => (u i).trans_le le,v,w,z⟩,k Q (fun i => (u i).le) w v⟩

theorem realizes (a : ((ref I).model.wrap fit).Closed)
    (yes : Retains ((ref I).model.wrap fit) ε) (he : 0 < ε) :
    ∃ (Q : Points I) (n : Skin I → V),
      Prepared I (system I) ((ref I).model.wrap fit).position ε Q n ∧ Realized I Q := by
  obtain ⟨_,d,hd,g⟩ := nominal I ((ref I).model.wrap fit) a
  have k : 0 < Crossing.Canonical.parameter I := (ref I).S.pos
  have e := lt_min he (lt_min (half_pos (pow_pos k 100)) (by positivity : 0 < d/4))
  exact combine I (system I) (p:=((ref I).model.wrap fit).position)
    (min_le_left _ _) (prepare I fit a e)
    (fun Q => actual_motion I fit a yes hd g (Q:=Q))

#print axioms actual_motion
#print axioms realizes
end TriangleTree.Book.Jacket.Repaired
end
