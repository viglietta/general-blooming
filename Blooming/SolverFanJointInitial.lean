import SolverFanJointCongruent
import SolverFanJointReading

noncomputable section
namespace TriangleTree.Crossing.Fans
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open Blade (Chain Isometric)
open Blade.Joint
open FanSample (rowChart colChart rowTurns colTurns bound)
open SaddleShell (Placement)
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 420000

variable {ι U : Type} [TopologicalSpace U] {k : ℕ}
    {I : SingleCut.Instance k} {r : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

namespace Reading
variable {a : Layout I ι} {F : U → ι → Face} {b : BoardSize I r (bound I)}
    (H : Reading S T a F b)

variable {s : U}

theorem from_start
    (m : ∀ j, Book.Spine.Moving fun x => F x j)
    (d : ∀ x j, SameLengths (F x j) (F s j))
    (l : ∀ x i, Linked fun q => F x (a.addrL i q))
    (r : ∀ x j, Linked fun q => F x (a.addrR j q))
    (L : ∀ i, ∃ P : Placement, ∀ q, F s (a.addrL i q) =
      transport P ((rowChart S T b.modest i).chain.face q))
    (R : ∀ j, ∃ P : Placement, ∀ q, F s (a.addrR j q) =
      transport P ((colChart S T b.modest j).chain.face q)) : Reading S T a F b := by
  refine ⟨m,l,r,?_,?_⟩
  · intro x i q
    obtain ⟨P,h⟩ := L i
    exact (d x _).trans (same_lengths (P := P) (h q).symm)
  intro x j q
  obtain ⟨P,h⟩ := R j
  exact (d x _).trans (same_lengths (P := P) (h q).symm)

theorem initial_one
    (L : ∀ i, ∃ P : Placement, ∀ l, F s (a.addrL i l) =
      transport P ((rowChart S T b.modest i).chain.face l))
    (R : ∀ j, ∃ P : Placement, ∀ l, F s (a.addrR j l) =
      transport P ((colChart S T b.modest j).chain.face l)) :
    ∀ j, (H.system s).cost r j ≤ 1 := by
  rintro (i|j)
  · obtain ⟨P,h⟩ := L i
    exact FanSample.rowCost S T b.modest i (H.rigidL s i).toRigid
      (transported (C := (H.system s).left i) (D := (rowChart S T b.modest i).chain)
        (E := P) (FanSample.rowPlanar S T b.modest i) h)
  obtain ⟨P,h⟩ := R j
  exact FanSample.colCost S T b.modest j (H.rigidR s j).toRigid
    (transported (C := (H.system s).right j) (D := (colChart S T b.modest j).chain)
      (E := P) (FanSample.colPlanar S T b.modest j) h)

theorem initial
    (L : ∀ i, ∃ P : Placement, ∀ l, F s (a.addrL i l) =
      transport P ((rowChart S T b.modest i).chain.face l))
    (R : ∀ j, ∃ P : Placement, ∀ l, F s (a.addrR j l) =
      transport P ((colChart S T b.modest j).chain.face l)) :
    ∀ j, (H.system s).cost r j ≤ 10000 :=
  fun j => (H.initial_one L R j).trans (by norm_num)

#print axioms initial
end Reading
end TriangleTree.Crossing.Fans
