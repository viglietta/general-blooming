import PrecisionData

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

open scoped Classical
variable {J : X → Type} {r : X → ℝ} {a b : ∀ x, J x → ℝ}

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (Layout Listed list labels)
open FiniteDrawing.Binary (pack)
variable {E : X → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]


open SaddleMount.TrianglePair.Approx.Quant

theorem Tame.round (t : Tame s f) {n : X → ℕ} (h : Tally s n) :
    ∃ a : X → ℚ, Q s a ∧ ∀ i,
      |(a i:ℝ)-f i| ≤ step (n i) ∧ (f i = 0 → a i = 0) ∧ (0 < f i → 0 < (a i:ℝ)) := by
  obtain ⟨k,j,w⟩ := t.self.1.separated
  obtain ⟨a,p,e⟩ := t.self.2 (h.add (j.add (Tally.const s 2)))
  have g := p.abs.lt (readTiny (j.add (Tally.const s 1)))
  refine ⟨_,Q.ite g (Q.const s 0) p,fun i => ?_⟩
  have b := (e i).trans (step_down (Nat.le_add_left _ _))
  have v : |a i| < tiny (k i+1) ↔ f i = 0 := by
    rw [← detect (x:=f i) (a:=a i) (k:=k i) (w i) b,←tiny_eq]
    exact_mod_cast Iff.rfl
  by_cases z : f i = 0
  · rw [ite_eq_left (v.mpr z),z,Rat.cast_zero,sub_zero,abs_zero]
    exact ⟨(step_pos _).le,fun _ => rfl,fun p => (lt_irrefl _ p).elim⟩
  rw [ite_eq_right (mt v.mp z)]
  refine ⟨(e i).trans (step_down (Nat.le_add_right _ _)),fun t => (z t).elim,fun F => ?_⟩
  have r : step (k i) ≤ |f i| := w i z
  rw [abs_of_pos F] at r
  rw [show k i+2=k i+1+1 by rfl,halve,halve] at b
  linarith only [r,F,(abs_le.mp b).1]

omit [∀ x, Fintype (E x)] in
theorem joint_lower (l : Listed s E) {u : ∀ x, E x → ℝ}
    (h : Tame (Computes.extend s (labels E)) (fun z => u z.1 z.2)) :
    ∃ n : X → ℕ, Tally s n ∧ ∀ x i j, u x i < u x j → step (n x) ≤ u x j - u x i := by
  let t := Computes.extend s (labels E)
  let W := fun y : Sigma E => E y.1
  let Z := Computes.extend t (labels W)
  have left := h.lift Sigma.fst (Computes.outer t (labels W))
  have right := h.lift (fun z : Sigma W => ⟨z.1.1,z.2⟩)
    (((Computes.outer s (labels E)).weaken (labels W)).pair (Computes.inner t (labels W)))
  obtain ⟨k,p,e⟩ := (right.sub left).self.1.separated
  obtain ⟨a,b,c⟩ := envelope (l.lift Sigma.fst (Computes.outer s (labels E))) p
  obtain ⟨d,g,r⟩ := envelope l b
  refine ⟨d,g,fun x i j h => ?_⟩
  have y := sub_pos.mpr h
  have v : step (k ⟨⟨x,i⟩,j⟩) ≤ |u x j-u x i| := e ⟨⟨x,i⟩,j⟩ y.ne'
  rw [abs_of_pos y] at v
  exact (step_down ((c ⟨x,i⟩ j).trans (r x i))).trans v

omit [∀ x, Fintype (E x)] in
theorem ordered (l : Listed s E) {u : ∀ x, E x → ℝ}
    (h : Tame (Computes.extend s (labels E)) (fun z => u z.1 z.2)) {n : X → ℕ} (k : Tally s n) :
    ∃ q : ∀ x, E x → ℚ, Q (Computes.extend s (labels E)) (fun z => q z.1 z.2) ∧
      ∀ x i, |(q x i:ℝ)-u x i| ≤ step (n x) ∧ ∀ j, u x i < u x j → (q x i:ℝ) < q x j := by
  obtain ⟨m,r,w⟩ := joint_lower l (u:=u) h
  obtain ⟨q,a,e⟩ := h.self.2 ((k.add (r.add (Tally.const s 2))).weaken (labels E))
  refine ⟨fun x i => q ⟨x,i⟩,a,fun x i =>
    ⟨(e ⟨x,i⟩).trans (step_down (Nat.le_add_right _ _)),fun j z => ?_⟩⟩
  have L (t : E x) : |(q ⟨x,t⟩:ℝ)-u x t| ≤ step (m x+1+1) :=
    (e ⟨x,t⟩).trans (step_down (Nat.le_add_left _ _))
  simp only [halve] at L
  linarith only [w x i j z,step_pos (m x),(abs_le.mp (L i)).2,(abs_le.mp (L j)).1]

#print axioms Tame.round
#print axioms ordered
end PairedInteger.Radical
end
