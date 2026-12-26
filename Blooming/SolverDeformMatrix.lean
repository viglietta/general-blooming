import ShellEdges

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

open SaddleShell (volume)

def affine (a b c d p : Point) :=
  a + (p.1 • (b-a) + p.2.1 • (c-a) + p.2.2 • (d-a))

def orient (a b c d : Point) := volume (b-a) (c-a) (d-a)

def columns (u v w p : Point) := p.1 • u + p.2.1 • v + p.2.2 • w

theorem volume_columns (u v w p q r : Point) :
    volume (columns u v w p) (columns u v w q) (columns u v w r) =
      volume u v w * volume p q r := by
  simp only [volume,columns,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem columns_sub (u v w p q : Point) :
    columns u v w (q-p) = columns u v w q - columns u v w p := by
  simp only [columns,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel

theorem oriented (a b c d x y z w : Point) :
    orient (affine a b c d x) (affine a b c d y) (affine a b c d z) (affine a b c d w) =
      orient a b c d * orient x y z w := by
  have e (p : Point) : affine a b c d p - affine a b c d x =
      columns (b-a) (c-a) (d-a) (p-x) := by
    rw [columns_sub]
    unfold affine columns
    abel
  rw [orient,e,e,e,volume_columns]
  rfl

#print axioms oriented
end TriangleTree.Deform
