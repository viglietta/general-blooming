import SolverDeformAvoid

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

open SaddleShell (volume)

structure Vectors where
  a : Point
  b : Point
  c : Point

namespace Vectors

def cost (x y : Vectors) := Cubic.cost
  (volume x.a x.b x.c)
  (volume y.a x.b x.c + volume x.a y.b x.c + volume x.a x.b y.c)
  (volume x.a y.b y.c + volume y.a x.b y.c + volume y.a y.b x.c)
  (volume y.a y.b y.c)

def atTime (x y : Vectors) (s : ℝ) :=
  volume (x.a + s • y.a) (x.b + s • y.b) (x.c + s • y.c)

theorem expand (x y : Vectors) (s : ℝ) : atTime x y s =
    volume x.a x.b x.c + s * ((volume y.a x.b x.c + volume x.a y.b x.c + volume x.a x.b y.c) +
      s * ((volume x.a y.b y.c + volume y.a x.b y.c + volume y.a y.b x.c) +
        s * volume y.a y.b y.c)) := by
  simp only [atTime,volume,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem avoids {x y : Vectors} {s : ℝ} (p : 0 < s) (h : s * cost x y < 1)
    (nonflat : x.atTime y 1 ≠ 0) : x.atTime y s ≠ 0 := by
  rw [expand] at nonflat ⊢
  unfold cost at h
  exact Cubic.avoids p h nonflat

#print axioms avoids
end Vectors
end TriangleTree.Deform
