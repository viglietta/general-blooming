import IntegerTriangleHard
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open TriangleTree.Comparisons TriangleTree.Comparisons.Wing TriangleTree.FanSample
open TriangleTree.Book.Output

variable {k : ℕ} (I : SingleCut.Instance k)

def contacts := Fintype.card (Σ i : A I, rowPlace I i)

theorem column_contacts : contacts I = Fintype.card (Σ j : B I, colPlace I j) :=
  Fintype.card_congr
    ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => ⟨p.2.1,p.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩

theorem row_fan_size : Fintype.card (RowFan I) = 2 * contacts I := by
  unfold RowFan contacts
  rw [Fintype.card_sigma,Fintype.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_fin,rowLen]

theorem col_fan_size : Fintype.card (ColFan I) = 2 * contacts I := by
  unfold ColFan
  rw [column_contacts,Fintype.card_sigma,Fintype.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_fin,colLen]

theorem exact_count :
    4 * Fintype.card (Tag I) + 4 =
      16 * contacts I + 8 * (Fintype.card (A I) + Fintype.card (B I)) + 20 := by
  have l : Fintype.card (A I) = 5 * budget I + 47 := (counts I).1
  have r : Fintype.card (B I) = 5 * budget I + 65 := (counts I).2
  simp only [Tag,Labels,Body,Fans,Supports,Pages,RowPages,ColPages,Balance.Zigzag.Cut,
    Boundary,RowEdge,ColEdge,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,
    row_fan_size,col_fan_size]
  omega

#print axioms exact_count
end ContinuousBlooming.Drawings.Integer.Triangles
end
