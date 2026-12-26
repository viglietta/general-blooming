import IntegerTriangleWing
import QuantCompact

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid
open TriangleTree.Deform

def unit (a b x : V) (K : ℕ) := free (axis a b x K)

theorem cycle (a b x : V) (K : ℕ) : unit a b x K = unit x a b K := by
  have e : cross (a-x) (b-x) = cross (x-b) (a-b) := by
    ext <;> simp [cross] <;> ring
  rw [unit,unit,axis,axis,e]

theorem dot_cross (u v w : V) : dot (cross u v) w = dot u (cross v w) := by
  unfold cross dot
  ring

theorem dot_end (u v : V) : dot (cross u v) u = 0 ∧ dot (cross u v) v = 0 := by
  constructor <;> unfold dot cross <;> ring

def hit (u v w p r : V) := projectRay p (cross u v) r w

theorem hit_eq {u v w p r : V} (nz : dot u (cross v w) ≠ 0) :
    hit u v w p r = meet (u,dot p u) (v,dot p v) (w,dot r w) := by
  symm
  apply meet_eq (a:=(u,dot p u)) (b:=(v,dot p v)) (c:=(w,dot r w)) nz
  · simp [hit,projectRay,reach,dot_add,dot_scale,(dot_end u v).1]
  · simp [hit,projectRay,reach,dot_add,dot_scale,(dot_end u v).2]
  exact incidence_ray (d:=cross u v) (m:=w) (by rw [dot_cross]; exact nz) _ _

theorem mark {u v w p r : V} (hu : dot u u = 1) (hv : dot v v = 1)
    (hw : dot w w = 1) (nz : dot u (cross v w) ≠ 0) :
    Seed p (hit u v w p r) u ∧ Seed p (hit u v w p r) v ∧ Seed r (hit u v w p r) w := by
  rw [hit_eq nz]
  have e := incidence (a:=(u,dot p u)) (b:=(v,dot p v)) (c:=(w,dot r w)) nz
  exact ⟨⟨hu,e.1.symm⟩,⟨hv,e.2.1.symm⟩,⟨hw,e.2.2.symm⟩⟩

def advance (a b c d x : V) (K : ℕ) (p r : V) :=
  hit (unit a b x K) (unit a c x K) (unit b d x K) p r

variable {α : Type} {e B p k K : ℕ} {f : α → R} {g : α → V} {a b c d x : α}

def loss (B p : ℕ) := marginBits B p + (B+3) + 8

theorem unit_error {u v w : V} {m j : ℕ}
    (ne : crossR (lift u-lift w) (lift v-lift w) ≠ 0) (b : j+m+5 ≤ K) :
    err (lift (unit u v w K)) (direction (crossR (lift u-lift w) (lift v-lift w))) ≤
    EffectivePlane.step (j+m+1)^2 := by
  have h := axis_free (K-4) ne
  rw [Nat.sub_add_cancel (by omega : 4 ≤ K)] at h
  exact h.trans (step2_down (by omega))

set_option maxHeartbeats 450000 in
theorem advance_close (z : Robust e B p f g)
    (h : Four.distinct (x,a,b,c)) (j : Four.distinct (x,a,b,d))
    {P D : V} (hp : err (lift P) (lift (g a)) ≤ EffectivePlane.step (k+loss B p)^2)
    (hd : err (lift D) (lift (g d)) ≤ EffectivePlane.step (k+loss B p)^2)
    (n : k+loss B p ≤ K) :
    let X := advance (g a) (g b) (g c) (g d) (g x) K P D
    err (lift X) (lift (g x)) ≤ EffectivePlane.step k^2 ∧
    Seed P X (unit (g a) (g b) (g x) K) ∧ Seed P X (unit (g x) (g a) (g c) K) ∧
    Seed D X (unit (g b) (g d) (g x) K) := by
  let J := k+marginBits B p+3
  let M := B+3
  have size (i j : α) : len (lift (g i)-lift (g j)) ≤ (2:ℝ)^(2*M) :=
    span_points (length_bound (z.size i)) (length_bound (z.size j))
  obtain ⟨ab,ac,bd,sep⟩ := direction_bound (size a x) (size b x) (size c x) (size d x)
    (z.clear.triple_bound h) (z.clear.triple_bound j)
  have en : J+M+5 ≤ K := by unfold J M loss at *; omega
  have e₁ := unit_error ab en
  have e₂ := unit_error ac en
  have e₃ := unit_error bd en
  have small := step2_down (show J+M+1 ≤ k+loss B p by unfold J M loss; omega)
  have u := anchor_residual (free_unit _) (perpendicular _ _ _).1 (size x a) (hp.trans small) e₁
  have v := anchor_residual (free_unit _) (perpendicular _ _ _).1 (size x a) (hp.trans small) e₂
  have w := anchor_residual (free_unit _) (perpendicular _ _ _).2 (size x d) (hd.trans small) e₃
  have high := step2_down (show J ≤ J+M+1 by omega)
  obtain ⟨nz,close⟩ := meet_close (k:=k) (d:=marginBits B p)
    (a:=firstPlane (g a) (g b) (g x) P K) (b:=firstPlane (g a) (g c) (g x) P K)
    (c:=firstPlane (g b) (g d) (g x) D K)
    (free_unit _) (free_unit _) (free_unit _) (direction_unit ac) (direction_unit bd)
    sep (e₁.trans high) (e₂.trans high) (e₃.trans high) u v w
  intro X
  have t : dot (unit (g a) (g b) (g x) K)
      (cross (unit (g a) (g c) (g x) K) (unit (g b) (g d) (g x) K)) ≠ 0 := nz
  refine ⟨?_,?_⟩
  · unfold X advance
    rw [hit_eq t]
    exact close
  rw [← cycle (g a) (g c) (g x) K]
  exact mark (free_unit _) (free_unit _) (free_unit _) t

#print axioms advance_close
end SaddleMount.TrianglePair.Wing
