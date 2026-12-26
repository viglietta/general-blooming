import AxisRealized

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
open Book.Jacket.Grid

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

include h ord


theorem charted_equivalence :
    ∃ μ ε, Scalar s μ ∧ Scalar s ε ∧
      ∃ f : ∀ x, (charted (I x)).model.Fits (μ x),
        OnSites s (fun x => (selectedCase (I x) (f x)).position) ∧
        ∀ x, (selectedCase (I x) (f x)).Closed ∧ 0 < ε x ∧
          (∀ Q : Points (I x), Deform.General (locatedAt (I x) Q) →
            (∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved (I x) Q Y W) →
            (∀ i, dist (locatedAt (I x) Q i) ((selectedCase (I x) (f x)).position i) ≤ ε x) →
            Realized (I x) Q) ∧
          ∃ (Q : Points (I x)) (m : Skin (I x) → SaddleMount.ExplicitNormal.V),
            Prepared (I x) (system (I x)) (selectedCase (I x) (f x)).position (ε x) Q m ∧
              Realized (I x) Q := by
  obtain ⟨μ,d,z,k,f,w,p⟩ := charted_motion h ord
  let A := fun x => selectedCase (I x) (f x)
  have c : ∀ x, (A x).Closed := fun x => (p x).1
  obtain ⟨g,u,v⟩ := repaired_gap h ord A w c
  have b := (charted_production h ord).radius
  have e := Safe.cap k (fun x => (p x).2.1)
  have j := Safe.cap ((b.pow 100).div (Scalar.numeral s 2))
    (fun x => half_pos (pow_pos (charted (I x)).S.pos 100))
  have l := Safe.cap (u.div (Scalar.numeral s 4))
    (fun x => div_pos (v x).1 (by norm_num))
  obtain ⟨δ,r,a⟩ := e.and (j.and l)
  refine ⟨μ,δ,z,r,f,w,fun x => ⟨c x,(a x).1,?_⟩⟩
  obtain ⟨d₁,d₂,d₃⟩ := (a x).2 _ (a x).1 le_rfl
  have works (Q : Points (I x)) (regular : Deform.General (locatedAt (I x) Q))
      (mark : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved (I x) Q Y W)
      (close : ∀ i, dist (locatedAt (I x) Q i) ((A x).position i) ≤ δ x) :
      Realized (I x) Q :=
    actual_motion (I x) (f x) (c x) (p x).2.2 (v x).1 (v x).2
      (fun i => (close i).trans (le_min d₁ (le_min d₂ d₃))) regular mark
  exact ⟨works,Repaired.combine (I x) (system (I x)) (p:=(A x).position) le_rfl
    (prepare (I x) (f x) (c x) (a x).1) (fun Q t m n => works Q m n t)⟩

#print axioms charted_equivalence
end TriangleTree.SmallTest
end
