import FiniteDrawing

noncomputable section
namespace SmallLock
open SaddleShell

def toPt (p : ℤ × ℤ × ℤ) : Point := (p.1, p.2.1, p.2.2)

def scaled (d : ℤ) (p : ℤ × ℤ × ℤ) : Point := (d : ℝ)⁻¹ • toPt p

end SmallLock

