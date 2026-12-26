import GridFloor
import GridRobust

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx
open FiniteDrawing.Compile.Serial (Computes)

def gridCoordinate (b k i d : ℕ) (x : ℚ) : ℚ :=
  (2^(6*k+1) * whole (2^b*x) + (i:ℚ)^d) / 2^(Grid.tier b k)

def tagPoint (b k i : ℕ) (x : V) : V :=
  (gridCoordinate b k i 1 x.1, gridCoordinate b k i 2 x.2.1, gridCoordinate b k i 3 x.2.2)

theorem tagPoint_eq (b k i : ℕ) (x : V) :
    tagPoint b k i x = Grid.point b k (lift x) i := by
  ext <;> simp only [tagPoint,gridCoordinate,whole_floor,Grid.point,Grid.grid,Grid.fraction,
    Grid.coarse,Grid.tag,Grid.modulus,Grid.moment,lift,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> push_cast <;> ring

variable {X : Type} {s : X → Word} {k i b : X → ℕ} {r : X → ℚ} {v : X → V}

theorem Q.gridCoordinate (f : Q s r) (hb : Tally s b) (hk : Tally s k) (hi : Tally s i)
    (d : ℕ) : Q s (fun x => PairedInteger.gridCoordinate (b x) (k x) (i x) d (r x)) := by
  have m := ((Tally.const s 6).mul hk).add (Tally.const s 1)
  exact ((m.binaryPower.mul (hb.binaryPower.mul f).whole).add (hi.asRat.pow d)).div
    (m.add hb).binaryPower

theorem VecQ.tagPoint (f : VecQ s v) (hb : Tally s b) (hk : Tally s k) (hi : Tally s i) :
    VecQ s (fun x => PairedInteger.tagPoint (b x) (k x) (i x) (v x)) :=
  VecQ.mk (f.x.gridCoordinate hb hk hi 1)
    (f.y.gridCoordinate hb hk hi 2) (f.z.gridCoordinate hb hk hi 3)

theorem VecQ.gridPoint (f : VecQ s v) (hb : Tally s b) (hk : Tally s k) (hi : Tally s i) :
    VecQ s (fun x => Grid.point (b x) (k x) (lift (v x)) (i x)) :=
  (f.tagPoint hb hk hi).change (fun _ => congrArg vcode (tagPoint_eq _ _ _ _))

#print axioms tagPoint_eq
#print axioms VecQ.gridPoint

end PairedInteger
