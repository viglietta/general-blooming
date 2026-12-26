import PrecisionSamples

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.NumericInput
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity (Word)
open Bridge PairedInteger PairedInteger.Radical
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.EffectivePlane SaddleMount.ExplicitNormal
open SaddleMount.TrianglePair.Approx.Quant
open SaddleShell (Point)
open Casing (Site)
open scoped Classical
set_option maxHeartbeats 470000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}


open TriangleTree.SmallTest Attach.AxisChart Development
open SaddleMount.TrianglePair (vertical)
open TriangleTree.Deform (General)

def LocalModel {m : ℕ} (J : SingleCut.Instance m) (P : Points J) (e : ℕ) : Prop :=
  Standing J (lift ∘ P) ∧
  ∀ Q : Points J, General (lift ∘ Q) →
    (∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved J Q Y W) →
    (∀ i, dist (lift (Q i)) (lift (P i)) ≤ step e) → Realized J Q

def Geometry {m : ℕ} (J : SingleCut.Instance m) (P : Points J) (e : ℕ) (west east : V) :=
  LocalModel J P e ∧ ∃ a b : ℚ, Real.sin (angle J) = (a:ℝ) ∧ Real.cos (angle J) = (b:ℝ) ∧
    a^2 + b^2 = 1 ∧ west = vertical b a ∧ east = vertical 1 0

structure Inputs (s : X → Word) {n : X → ℕ} (I : ∀ x, SingleCut.Instance (n x))
    (q : ∀ x, Points (I x)) (e : X → ℕ) (west east : X → V) : Prop where
  vertices : VecQ (Computes.extend s (Serial.labels (fun x => Site (I x)))) (fun z => q z.1 z.2)
  accuracy : Tally s e
  left : VecQ s west
  right : VecQ s east
  valid : ∀ x, Geometry (I x) (q x) (e x) (west x) (east x)

theorem sampled {m : ℕ} (J : SingleCut.Instance m) {p : Site J → Point} {ε : ℝ}
    (a : ∀ Q : Points J, General (locatedAt J Q) →
      (∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved J Q Y W) →
      (∀ i, dist (locatedAt J Q i) (p i) ≤ ε) → Realized J Q)
    {k : ℕ} (b : step k ≤ ε) {q : Points J}
    (u : Standing J (lift ∘ q))
    (v : ∀ i, dist (lift (q i)) ((forward (system J) ∘ p) i) ≤ step (k+2)) :
    LocalModel J q (k+2) := by
  refine ⟨u,fun Q t m g => a Q (general_back (system J) t) m (fun i => ?_)⟩
  have z := (dist_triangle _ _ _).trans (add_le_add (g i) (v i))
  change dist (lift (Q i)) (forward (system J) (p i)) ≤ _ at z
  rw [show k+2=k+1+1 by rfl,halve,halve] at z
  exact (control (system J) (lift (Q i)) (p i)).trans (by linarith only [z,b])

theorem models (h : Computes s (fun x => NCLWord.encode (I x))) :
    ∃ (q : ∀ x, Points (I x)) (e : X → ℕ) (west east : X → V), Inputs s I q e west east := by
  have o := fun x => Serial.ordered (I x)
  obtain ⟨μ,ε,_,p,f,v,z⟩ := Numeric.TriangleTree.SmallTest.charted_equivalence h o
  let C := fun x => selectedCase (I x) (f x)
  have y := position_time h o (p:=fun x => (C x).position) v
  have r : ∀ x, Standing (I x) (forward (system (I x)) ∘ (C x).position) :=
    fun x => aligned (I x) (f x) (z x).1
  obtain ⟨k,d,l⟩ := p.self.1.separated
  have g := d.add (Tally.const s 2)
  obtain ⟨a,b,u,w,t⟩ := exact_angles h
  obtain ⟨q,read,ok⟩ := samples (I:=I) (p:=fun x => forward (system (I x)) ∘ (C x).position)
    (Address.site_list h o) g y r u w t
  refine ⟨q,_,fun i => vertical (b i) (a i),fun _ => vertical 1 0,read,g,
    VecQ.mk (Q.const s 0) u.neg w,Computes.const s _,fun x => ?_⟩
  have pos := (z x).2.1
  have e := l x pos.ne'
  rw [abs_of_pos pos] at e
  exact ⟨sampled (I x) (p:=(C x).position) (z x).2.2.1 e (ok x).1 (ok x).2,
    a x,b x,(t x).1,(t x).2.1,(t x).2.2,rfl,rfl⟩

#print axioms models
end TriangleTree.Book.Jacket.Repaired.NumericInput
end
