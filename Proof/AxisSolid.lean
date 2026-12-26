import AxisLocated
import IntegerTriangleIndexed
import IntegerTriangleReplacement

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach.AxisChart Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Growth Growth.Cover Output Casing CutBook
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 375000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair.Approx
open TriangleTree.Deform



variable {ρ : ℝ} {a b : SaddleKin.V} (D : Attach.AxisChart.Data ρ a b)

def Prepared (p : Casing.Site I → Point) (ε : ℝ) (Q : Points I) (n : Skin I → SaddleMount.ExplicitNormal.V) : Prop :=
  (∀ x, dist ((backward D ∘ (SaddleMount.EffectivePlane.lift ∘ Q)) x) (p x) < ε) ∧
  (∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W) ∧
  (General ((backward D ∘ (SaddleMount.EffectivePlane.lift ∘ Q)))) ∧
  (∀ z : ℝ, 0 < z → General (fun i => z • SaddleMount.EffectivePlane.lift (Q i))) ∧
  (∀ w, (indexed I Q w (n w)).Valid Q) ∧
  ((roster I Q n).length = 4 * Fintype.card (Tag I) + 4) ∧
  (∀ w, indexed I Q w (n w) ∈ roster I Q n) ∧
  (BoundsBall (mesh (Repaired.complex I) (SaddleMount.EffectivePlane.lift ∘ Q))) ∧
  (∃ d > 0, Gap (Repaired.complex I) (SaddleMount.EffectivePlane.lift ∘ Q) d) ∧
  (FileFor (roster I Q n) Q)

theorem prepare_for {μ ε : ℝ} (C : Casing I μ) (a : C.Closed) (e : 0 < ε)
    (m : ∃ A B X Y U W : ℝ, A < B ∧ 0 < Y ∧ 0 < W ∧
      Aligned I (forward D ∘ C.position) A B X Y U W) :
    ∃ (Q : Points I) (n : Skin I → SaddleMount.ExplicitNormal.V), Prepared I D C.position ε Q n := by
  obtain ⟨A,B,X,Y,U,W,o,y,w,m⟩ := m
  obtain ⟨b,d,hd,g⟩ := nominal I C a
  have p := separates D g
  have q := transfers D b
  obtain ⟨Q,z,r,t,v,j,k,_⟩ := Repaired.solid I m o y.ne' w.ne' (half_pos e) (half_pos hd) p q
  obtain ⟨n,h,u,c,i⟩ := rows I v
  have l := scaled I z
  have back := general_back D (p:=SaddleMount.EffectivePlane.lift ∘ Q) z
  refine ⟨Q,n,?_,⟨Y,W,y,w,t⟩,back,l,h,c,i,j,⟨d/2/2,half_pos (half_pos hd),k⟩,file_for u l⟩
  intro x
  have E := control D (SaddleMount.EffectivePlane.lift (Q x)) (C.position x)
  exact lt_of_le_of_lt E ((lt_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp (r x))

theorem prepare {μ ε : ℝ} (f : (ref I).model.Fits μ)
    (a : ((ref I).model.wrap f).Closed) (e : 0 < ε) :
    ∃ (Q : Points I) (n : Skin I → SaddleMount.ExplicitNormal.V), Prepared I (system I) ((ref I).model.wrap f).position ε Q n :=
  prepare_for I (system I) ((ref I).model.wrap f) a e (aligned I f a)

#print axioms prepare
end TriangleTree.Book.Jacket.Repaired
end
