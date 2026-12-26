import GateSurfaceDef
import StripMovingDefs

noncomputable section
namespace SmallLock
open SaddleShell
open scoped Classical

structure StripFaces {α : Type} (D : FiniteDrawing.Data α)
    (P : Fin 10 → Point) (Q : Fin 18 → Point) (f0 f1 f2 f3 f4 f5 f6 : α) : Prop where
  n03 : f0 ≠ f3
  n06 : f0 ≠ f6
  n36 : f3 ≠ f6
  face0 : D f0 = {(P 0,Q 0),(P 1,Q 1),(P 8,Q 2)}
  face3 : D f3 = {(P 2,Q 4),(P 3,Q 5),(P 7,Q 3)}
  face6 : D f6 = {(P 4,Q 7),(P 5,Q 8),(P 6,Q 6)}
  p11 : (P 1,Q 1) ∈ D f1
  p17 : (P 7,Q 3) ∈ D f1
  p18 : (P 8,Q 2) ∈ D f1
  p22 : (P 2,Q 4) ∈ D f2
  p27 : (P 7,Q 3) ∈ D f2
  p28 : (P 8,Q 2) ∈ D f2
  p43 : (P 3,Q 5) ∈ D f4
  p46 : (P 6,Q 6) ∈ D f4
  p47 : (P 7,Q 3) ∈ D f4
  p54 : (P 4,Q 7) ∈ D f5
  p56 : (P 6,Q 6) ∈ D f5
  p57 : (P 7,Q 3) ∈ D f5

def StripStart (P : Fin 10 → Point) (d : ℝ) : Prop :=
  ∃ i ∈ Set.Ioo (0:ℝ) 1, ∃ j ∈ Set.Ioo (0:ℝ) 1,
    LockInit (d⁻¹ • P 7) (mix3 (d⁻¹ • P 7) (d⁻¹ • P 2) i)
      (mix3 (d⁻¹ • P 7) (d⁻¹ • P 3) j)
      (d⁻¹ • P 8) (d⁻¹ • P 1) (d⁻¹ • P 0)
      (d⁻¹ • P 6) (d⁻¹ • P 4) (d⁻¹ • P 5)

open FiniteDrawing

structure Flattening {α : Type} (D : Data α) where
  send : α → Point → ℝ → Point
  continuous : ∀ f, ∀ p ∈ polygon D f, Continuous (send f p)
  start : ∀ f, ∀ p ∈ polygon D f, send f p 0 = p
  rigid : ∀ f, ∀ p ∈ polygon D f, ∀ q ∈ polygon D f, ∀ t ∈ Set.Icc (0:ℝ) 4,
    sqDist (send f p t) (send f q t) = sqDist p q
  retains : ∀ f g, ∀ w ∈ D f, w ∈ D g → ∀ t ∈ Set.Icc (0:ℝ) 4,
    send f w.1 t = send g w.1 t
  terminal : PlanarFace {x | ∃ f, ∃ w ∈ D f, send f w.1 4 = x}

structure FaceInterior {α : Type} (D : Data α) (f : α) (p : Point) : Prop where
  mem : p ∈ polygon D f
  alone : single D p f
  strict : ∀ T, ActualFaces.ProperFace (polygon D f) T → p ∉ T

def Flattening.Collision {α : Type} {D : Data α} (N : Flattening D) (f g : α) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 4, ∃ p q : Point, FaceInterior D f p ∧ FaceInterior D g q ∧
    N.send f p t = N.send g q t

end SmallLock
