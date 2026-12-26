import SolverSampleClipFrame

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck
open FanSample.Clip (Interval)

variable {f g : Face} {X : V} {w : |δ| ≤ 3}

section
variable {s : A I → Interval} (M : RowMesh S T w s)

def TrimLeft (v : Blade I → ℝ) (f : Face) (P X : V) :=
  (f ∈ M.triangles ∧ coords P ∈ convexHull ℝ (vertices f) ∧ X = P) ∨
  (∃ i j, f = (rowTrim S T w i (s i)).chain.face j ∧
    Triangle (rowTrim S T w i (s i)) j P ∧ X = leftAt S i (v (.inl i)) P)

variable {M}

theorem TrimLeft.meet (a : TrimLeft M v f P X) (b : TrimLeft M v g Q X)
    (h : Stage S T v) (cut : ∀ i, (s i).u < 1) : Shared f g P Q := by
  rcases a with ⟨l,u,rfl⟩|⟨i,j,rfl,u,e⟩ <;>
    rcases b with ⟨m,t,z⟩|⟨k,o,rfl,t,z⟩
  · subst Q; exact M.contact l m u t
  · rw [z] at u ⊢
    exact h.rowTriangle w M l k o t u
  · rw [← z,e] at t ⊢
    exact (h.rowTriangle w M m i j u t).symm
  have a := e.symm.trans z
  rcases lt_trichotomy (orderL I k).val (orderL I i).val with b|b|b
  · exact (h.trimRows w i k b (cut k) u.contains t.contains a).elim
  · have eq := (orderL I).injective (Fin.ext b)
    subst k
    exact u.collision t (turn_inj a)
  exact (h.trimRows w k i b (cut i) t.contains u.contains a.symm).elim

#print axioms TrimLeft.meet
end

section
variable {s : B I → Interval} (M : ColMesh S T w s)

def TrimRight (v : Blade I → ℝ) (f : Face) (P X : V) :=
  (f ∈ M.triangles ∧ coords P ∈ convexHull ℝ (vertices f) ∧ X = P) ∨
  (∃ i j, f = (colTrim S T w i (s i)).chain.face j ∧
    Triangle (colTrim S T w i (s i)) j P ∧ X = rightAt T i (v (.inr i)) P)

variable {M}

theorem TrimRight.meet (a : TrimRight M v f P X) (b : TrimRight M v g Q X)
    (h : Stage S T v) (cut : ∀ i, 0 < (s i).l) : Shared f g P Q := by
  rcases a with ⟨l,u,rfl⟩|⟨i,j,rfl,u,e⟩ <;>
    rcases b with ⟨m,t,z⟩|⟨k,o,rfl,t,z⟩
  · subst Q; exact M.contact l m u t
  · rw [z] at u ⊢
    exact h.colTriangle w M l k o t u
  · rw [← z,e] at t ⊢
    exact (h.colTriangle w M m i j u t).symm
  have a := e.symm.trans z
  rcases lt_trichotomy (orderR I k).val (orderR I i).val with b|b|b
  · exact (h.trimCols w i k b (cut k) u.contains t.contains a).elim
  · have eq := (orderR I).injective (Fin.ext b)
    subst k
    exact u.collision t (turn_inj a)
  exact (h.trimCols w k i b (cut i) t.contains u.contains a.symm).elim

#print axioms TrimRight.meet
end

end TriangleTree.Book.Clear
