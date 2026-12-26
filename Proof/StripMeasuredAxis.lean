import StripMeasuredVertices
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
open SaddleMount.DividerPose
variable {r D : ℝ} (Z : Scheme J) (S : Scale J r D)

theorem onAxis {i t : Tile J} (e : Z.link i t) {P : Point}
    (p : P ∈ (Z.planar S i).front) (q : P ∈ (Z.planar S t).front) :
    ∃ x, pinAt Z S (rest J) t x = P := by
  have ne : t ≠ Scheme.root J := Z.child_ne e
  have v : ((Z.frame S t).basis P).2.1 = 0 := by
    rw [Z.section_height]
    obtain ⟨z,_,eq⟩ := p
    rw [←eq,Z.planar_height]
  obtain ⟨x,h⟩ := in_axis (F := Z.frame S t)
    (le_antisymm (Z.child_sign S e q) (Z.parent_sign S e p)) v (aligned Z S t ne)
  refine ⟨x,?_⟩
  rw [pinAt,FreeNet.Distributed.Twelve.Hinge.linked (rest J) e,h]
  obtain ⟨z,_,ez⟩ := (Z.front_iff S (Front.finish Z S) i P).mp p
  rw [←ez]
  rcases i with s|b
  · exact (carried (Z:=Z) (S:=S) (rest J) s _).trans
      (Z.at_rest S (Front.finish Z S) (.inl s) z)
  rcases t with _|_ <;> exact False.elim e

theorem onRim (i : Tile J) (k : ℕ) :
    let w := rim Z S (Front.finish Z S) i k
    w.1 ∈ (Z.planar S i).front ∧ w.2 ∈ (Z.planar S i).front := by
  let q := Front.finish Z S
  let W := tileView Z S q i
  have f (a : ℕ) : Z.spatial S q i (W.atNum a) ∈ (Z.planar S i).front := by
    apply (Z.front_iff _ _ _ _).mpr
    refine ⟨_,?_,rfl⟩
    rw [← Scheme.region_eq _ _ q]
    exact W.P.mem (W.P.labels W.i (W.select a))
  exact ⟨f _,f _⟩

theorem axes {i t : Tile J} (e : Z.link i t) (u : ℕ) (v : ℕ)
    (a : same (rim Z S (Front.finish Z S) i u) (rim Z S (Front.finish Z S) t v)) :
    let w := rim Z S (Front.finish Z S) i u
    ∃ x y, pinAt Z S (rest J) t x = w.1 ∧ pinAt Z S (rest J) t y = w.2 := by
  obtain ⟨f,g⟩ := onRim Z S i u
  obtain ⟨b,c⟩ := onRim Z S t v
  have z := And.intro b c
  have y : (rim Z S (Front.finish Z S) i u).1 ∈ (Z.planar S t).front ∧
      (rim Z S (Front.finish Z S) i u).2 ∈ (Z.planar S t).front := by
    rcases a with a|a <;> rw [a]
    · exact z
    exact ⟨c,b⟩
  obtain ⟨x,a⟩ := onAxis Z S e f y.1
  obtain ⟨w,d⟩ := onAxis Z S e g y.2
  exact ⟨x,w,a,d⟩

#print axioms axes
end Measured
end PairedInteger.Strip.Topology
end
