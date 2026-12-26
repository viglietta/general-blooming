import FiniteDrawing

noncomputable section
namespace SmallLock
open SaddleShell

def stripH (P Q : Point) : ℝ :=
  (P.1 - Q.1)^2 + (P.2.1 - Q.2.1)^2

def stripOffset (O U B : Point) : ℝ :=
  ((U.1 - B.1) - (U.1 - O.1) / 25000000)^2 +
  ((U.2.1 - B.2.1) - (U.2.1 - O.2.1) / 25000000)^2 +
  ((U.2.2 - B.2.2) - (U.2.2 - O.2.2) / 25000000)^2

structure StripInit (O M U B L : Point) : Prop where
  zlo : -10000000001/100000 < O.2.2
  zhi : O.2.2 < -9999999999/100000
  om : stripH O M < 6
  mlo : 1503/1000 < sqDist M U
  mhi : sqDist M U < 169/100
  olo : 10000000390 < sqDist O U
  ohi : sqDist O U < 10000000410
  off : stripOffset O U B < 1/1000000000000
  ul : sqDist U L < 1231/1000
  proj : 8092/1000000 < sqDist U L + sqDist B U - sqDist B L

structure StripRigid (O M U B L u b l : Point) : Prop where
  mu : sqDist M u = sqDist M U
  ou : sqDist O u = sqDist O U
  bu : sqDist b u = sqDist B U
  ob : sqDist O b = sqDist O B
  ul : sqDist u l = sqDist U L
  bl : sqDist b l = sqDist B L

end SmallLock
