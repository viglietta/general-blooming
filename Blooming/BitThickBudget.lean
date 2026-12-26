import BitThickData

namespace FreeNet.BitGrid
open Complexity SaddleKin

def joinCost (t : ℕ) := endpointCost t (frontCost t)
def cornerCost (t : ℕ) :=
  let b := frontCost t
  b+(scalarCost t b+b+intersectionCost b (joinCost t)+1)+1

theorem front_poly : PolynomialBound frontCost := by
  have c := PolynomialBound.constant
  have line := ((c 150).mul max_poly).add (c 60)
  have pt := ((c 6).mul line).add (c 3)
  have coord := (((c 2000).mul max_poly).add ((c 20).mul pt)).add (c 500)
  exact ((c 20).mul coord).add (c 13)

theorem shift_poly : PolynomialBound (fun t => scalarCost t (frontCost t)) := by
  have c := PolynomialBound.constant
  have m := (c 7).add ((c 4).mul exponent_poly)
  have z := ((c 6).mul front_poly).add (c 2)
  have p := z.add (m.mul (c (20+4)))
  exact (((c 2).mul p).add z).add (c 1)

theorem join_poly : PolynomialBound joinCost := by
  have c := PolynomialBound.constant
  have rhs := shift_poly.add (((c 6).mul front_poly).add (c 2))
  have i := (((c 4).mul rhs).add ((c 74).mul front_poly)).add (c 29)
  have r := ((((c 4).mul i).add ((c 10).mul front_poly)).add rhs).add (c 6)
  exact ((c 3).mul (front_poly.add r)).add (c 2)

theorem corner_poly : PolynomialBound cornerCost := by
  have c := PolynomialBound.constant
  have i := (((c 4).mul join_poly).add ((c 74).mul front_poly)).add (c 29)
  exact (front_poly.add (((shift_poly.add front_poly).add i).add (c 1))).add (c 1)

theorem angle_test {r f : SaddleKin.V} {φ : ℝ}
    (hr : 0 < SaddleKin.sq r) (hf : 0 < SaddleKin.sq f)
    (hφ : φ ∈ Set.Icc (4*Real.pi/9) (5*Real.pi/9))
    (h : dot r f = -(lengthV r*lengthV f)*Real.cos φ) :
    Transverse r f := by
  obtain ⟨l,u,_⟩ := SaddleShell.initial_section hφ
  have c : |Real.cos φ| ≤ 1/5 := abs_le.mpr ⟨by linarith,by linarith⟩
  have p := mul_pos (positiveV hr) (positiveV hf)
  refine ⟨hr,hf,?_⟩
  rw [h,abs_mul,abs_neg,abs_of_pos p]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left c p.le

theorem ordinary_corner {t : ℕ} {d s j x : SaddleKin.V} {u v : ℝ}
    (a : Offset t (frontCost t) d 20 true) (hd : Vec (frontCost t) d)
    (hs : Vec (frontCost t) s) (hj : Vec (frontCost t) j) (hx : Vec (frontCost t) x)
    (hu : Height (joinCost t) u) (hv : Height (joinCost t) v)
    (ns : dot d s = 0) (nj : dot d j = 0) (h : gram s j ≠ 0) :
    ∃ w : SaddleKin.V, Vec (cornerCost t) (add x w) ∧
      ∀ p : ℝ, dot d (sm p w) = p*a.rhs ∧ dot s (sm p w) = p*u ∧ dot j (sm p w) = p*v :=
  rear_corner a hd hs hj hx hu hv ns nj h

theorem independent_side {t : ℕ} {j : SaddleKin.V} {high : Bool}
    (a : Offset t (frontCost t) j 10 high) (hj : Vec (frontCost t) j) :
    Height (joinCost t) a.rhs :=
  (a.rhs_bits hj).mono (by unfold joinCost endpointCost rearCost; omega)

end FreeNet.BitGrid

#print axioms FreeNet.BitGrid.corner_poly
#print axioms FreeNet.BitGrid.ordinary_corner
#print axioms FreeNet.BitGrid.angle_test
