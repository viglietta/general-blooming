import StripTopologyMetric

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set SaddleShell SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (lift)
open SaddleKin (V sub dot cross coords)
open SaddlePolygon.Boundary (turn)
open ShellScale (tiny tiny_anti tiny_pos tiny_le_one)
open ShellScale.Rational (TripleCost height_box sq_cost)


def marginBits (b : ℕ) := areaBits b + 2*b + 8

theorem margin_products {μ ε : ℝ} {b : ℕ}
    (a : μ ≤ tiny (marginBits b)) (d : ε ≤ tiny (marginBits b)) :
    μ * (6*2^b * (6*2^b)) + 20*2^b*ε ≤ tiny (areaBits b) := by
  let T := tiny (marginBits b)
  let B := (2:ℝ)^b
  have h : 1 ≤ B := one_le_pow₀ (by norm_num)
  have x : T * (B*B) * 256 = tiny (areaBits b) := by
    unfold T B tiny marginBits
    rw [pow_add,pow_add,mul_comm 2 b,pow_mul,pow_two]
    field_simp
    ring
  have e : 20*B*T ≤ 20*B*B*T := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by linarith only [h]) h) (tiny_pos _).le
  have g := mul_le_mul_of_nonneg_right a (show 0 ≤ 6*B*(6*B) by positivity)
  have w := mul_le_mul_of_nonneg_left d (show 0 ≤ 20*B by positivity)
  change μ*(6*B*(6*B)) + 20*B*ε ≤ _
  change μ*(6*B*(6*B)) ≤ T*(6*B*(6*B)) at g
  change 20*B*ε ≤ 20*B*T at w
  linarith only [g,w,x,e,tiny_pos (areaBits b)]

def Located (J : SingleCut.Instance m) (i : Tile J) (P : Original) (ε : ℝ) :=
  ∃ labelAt : P.Edge ≃ Fin (sideCount J i),
    ∀ k, close ε (P.corner k false) (reference J i (labelAt k))

namespace Located
variable {i : Tile J} {P : Original} {ε μ : ℝ}

theorem atVertex (h : Located J i P ε) :
    ∃ f : P.polygon.Vertex ≃ Fin (sideCount J i), ∀ k : P.polygon.Vertex,
      close ε (onPlane P.frame k.val) (reference J i (f k)) := by
  obtain ⟨p,a⟩ := h
  refine ⟨(P.polygon.labels P.start).symm.trans p,?_⟩
  intro k
  obtain ⟨j,rfl⟩ := (P.polygon.labels P.start).surjective k
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact a j

theorem length_le (h : Located J i P ε) (e : ε ≤ 1) (v : P.polygon.Vertex) :
    P.polygon.len v ≤ 6*2^(digitsNeeded J) := by
  obtain ⟨f,d⟩ := h.atVertex
  let B := (2:ℝ)^digitsNeeded J
  have l : 1 ≤ B := one_le_pow₀ (by norm_num)
  let V (w : P.polygon.Vertex) := pt (onPlane P.frame w.val)
  have n (w : P.polygon.Vertex) : len (V w) ≤ 3*B := by
    refine (norm_diff _ _).trans ((add_le_add (d w) (nominal_box J i (f w))).trans ?_)
    change ε + 2*B ≤ 3*B
    linarith only [l,e]
  have u : P.polygon.len v = sep (V (P.polygon.next v)) (V v) := by
    apply (sq_eq_sq₀ (P.polygon.len_pos v).le (sep_nonneg _ _)).mp
    rw [sep_sq,SaddlePolygon.Boundary.Outline.len,Real.sq_sqrt (by positivity)]
    exact (measure P.frame v.val (P.polygon.next v).val).symm
  rw [u]
  exact (sub_le _ _).trans ((add_le_add (n _) (n _)).trans_eq (by unfold B; ring))

theorem turn_lower (h : Located J i P ε)
    (u : μ ≤ tiny (marginBits (digitsNeeded J))) (d : ε ≤ tiny (marginBits (digitsNeeded J)))
    {a b c : P.polygon.Vertex} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : 0 < SaddlePolygon.Boundary.turn a.val b.val c.val) :
    μ * (6*2^(digitsNeeded J)*(6*2^(digitsNeeded J))) ≤ SaddlePolygon.Boundary.turn a.val b.val c.val := by
  obtain ⟨f,v⟩ := h.atVertex
  have r := nominal_area J (f.injective.ne ab) (f.injective.ne ac) (f.injective.ne bc)
  have w := area_cost (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (d.trans (tiny_le_one _))
    (v a) (v b) (v c) (nominal_box J i _) (nominal_box J i _) (nominal_box J i _)
  rw [area_plane,abs_of_pos s] at w
  exact le_of_add_le_add_right ((margin_products u d).trans (r.trans w))

theorem margin (h : Located J i P ε)
    (s : μ ∈ Ioo (0:ℝ) (1/100)) (u : μ ≤ tiny (marginBits (digitsNeeded J)))
    (d : ε ≤ tiny (marginBits (digitsNeeded J))) : P.polygon.Margin μ := by
  have a := h.length_le (d.trans (tiny_le_one _))
  have l := P.polygon.len_pos
  refine ⟨s,?_,?_⟩
  · intro v
    rw [P.polygon.det_formula,le_div_iff₀ (mul_pos (l _) (l _))]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (a _) (a _) (l _).le ((l v).le.trans (a v))) s.1.le).trans ?_
    have q : v ≠ P.polygon.next (P.polygon.next v) := by
      simpa using P.polygon.distinct (P.polygon.next v)
    exact h.turn_lower u d (P.polygon.edge_next v).diff q (P.polygon.edge_next _).diff
      ((P.polygon.edge_next v).support _ q (P.polygon.edge_next _).diff)
  intro v k ne pk
  rw [P.polygon.slack_formula,le_div_iff₀ (l _)]
  have e : P.polygon.next k ≠ v := fun t => pk (by rw [←t,P.polygon.prev_next])
  have j : 1 ≤ 6*(2:ℝ)^(digitsNeeded J) := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num))
  exact (mul_le_mul_of_nonneg_left ((a k).trans
    (le_mul_of_one_le_right (by positivity) j)) s.1.le).trans
      (h.turn_lower u d (P.polygon.edge_next _).diff ne.symm e
        ((P.polygon.edge_next k).support _ ne.symm e))

#print axioms margin
end Located

end PairedInteger.Strip.Topology
end
