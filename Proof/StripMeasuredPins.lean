import StripMeasuredAxis
import StripMeasuredSide
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

namespace Measured
variable {i t : Tile J}

theorem baseRim {r D : ℝ} (Z : Scheme J) (S : Scale J r D) (q u : Blade J → ℝ)
    (p : DividerTree.Support (groups J)) (k : ℕ) :
    rim Z S q (.inl p) k = rim Z S u (.inl p) k := by
  simp only [rim,tileView,Scheme.rawHead,Scheme.sheet,Sum.elim_inl,Scheme.spatial]

theorem hingeAxis (e : (build J).link i t) :
    let a := outer J i t e
    ∃ x y, pinAt (build J) (explicit_scale J) (rest J) t x = reference J i a ∧
      pinAt (build J) (explicit_scale J) (rest J) t y = reference J i (step a) := by
  intro a
  have ne := (parent_iff.mp e).1
  let Z := build J
  let S := explicit_scale J
  have r := (contacts Z S (Front.finish Z S) t ne).2.2.2
  change same (rim Z S (Front.finish Z S) (parent J t) (sides J t).1)
    (rim Z S (Front.finish Z S) t (sides J t).2) at r
  rw [(parent_iff.mp e).2] at r
  have d : rim Z S (Front.finish Z S) i (sides J t).1 = rim Z S (initial J) i (sides J t).1 := by
    rcases i with p|b
    · exact baseRim _ _ _ _ _ _
    rcases t with _|_ <;> exact False.elim e
  have f : rim Z S (initial J) i (sides J t).1 = (reference J i a,reference J i (step a)) := by
    rw [reference,reference,label_spec,label_spec,step_val]
    rfl
  obtain ⟨x,y,h,g⟩ := axes Z S e (sides J t).1 (sides J t).2 r
  rw [d,f] at h g
  exact ⟨x,y,h,g⟩

theorem pins {P : Pattern J} (h : P.located ε) (l : 10*box J ≤ M) (b : ℕ) :
    Attempts.Pins (build J) (explicit_scale J) P.assembly.surface (tiny (spanBits J b)) M ε := by
  intro i t e
  let a := outer J i t e
  let p := fun i k => (P.rim i).spatial (P.frame i) k
  obtain ⟨x,y,f,g⟩ := hingeAxis e
  refine ⟨x,y,p i a,p i (step a),?_⟩
  dsimp only
  rw [f,g]
  refine ⟨long b a,small l a,h i a,h i (step a),
    actual _ _ _,?_,actual _ _ _,?_⟩
  · rcases (P.matching _ _ e).ends with q|q <;> rw [show p i a = _ from q.1] <;> exact actual _ _ _
  rcases (P.matching _ _ e).ends with q|q <;> rw [show p i (step a) = _ from q.2] <;> exact actual _ _ _

#print axioms pins
end Measured
end PairedInteger.Strip.Topology
end
