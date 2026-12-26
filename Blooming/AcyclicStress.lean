import DividerSolve

noncomputable section
namespace SaddleMount.AcyclicStress

variable {L R E X J : Type}

inductive Walk (l : E → L) (r : E → R) : L ⊕ R → L ⊕ R → ℕ → Prop
  | stay (x) : Walk l r x x 0
  | forward {x n} (e : E) : Walk l r x (.inl (l e)) n →
      Walk l r x (.inr (r e)) (n+1)
  | backward {x n} (e : E) : Walk l r x (.inr (r e)) n →
      Walk l r x (.inl (l e)) (n+1)

def potential (U : L → ℝ) (V : R → ℝ) : L ⊕ R → ℝ
  | .inl i => U i
  | .inr j => -V j

theorem along {l : E → L} {r : E → R} {U : L → ℝ} {V : R → ℝ}
    {x y : L ⊕ R} {n : ℕ} {t : ℝ}
    (h : ∀ e, |U (l e) + V (r e)| ≤ t) (w : Walk l r x y n) :
    |potential U V x - potential U V y| ≤ n*t := by
  induction w with
  | stay => simp
  | @forward n e _ ih =>
    apply (abs_sub_le _ (potential U V (.inl (l e))) _).trans
    simpa only [potential,sub_neg_eq_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      using add_le_add ih (h e)
  | @backward n e _ ih =>
    apply (abs_sub_le _ (potential U V (.inr (r e))) _).trans
    rw [abs_sub_comm (potential U V (.inr (r e)))]
    simpa only [potential,sub_neg_eq_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      using add_le_add ih (h e)

variable [Fintype E]

structure Guards (E L R : Type) [Fintype E] where
  l : E → L
  r : E → R
  p : E → ℝ
  ρ : ℝ
  pos : 0 < ρ
  floor : ∀ e, ρ ≤ p e
  mass : ∑ e, p e = 1
  d : ℕ
  length : 0 < d
  connected : ∀ x y, ∃ n ≤ d, Walk l r x y n

namespace Guards

variable (G : Guards E L R) {U : L → ℝ} {V : R → ℝ}

def margin : ℝ := G.ρ / (4 * G.d)

theorem margin_pos : 0 < G.margin :=
  div_pos G.pos (mul_pos (by norm_num) (by exact_mod_cast G.length))

def Balanced (U : L → ℝ) (V : R → ℝ) :=
  ∑ e, G.p e * (U (G.l e) + V (G.r e)) = 0

theorem edge_bound (h : G.Balanced U V)
    (safe : ∀ e, -G.margin ≤ U (G.l e) + V (G.r e)) (e : E) :
    |U (G.l e) + V (G.r e)| ≤ 1 / (4 * (G.d:ℝ)) := by
  let f := fun i => U (G.l i) + V (G.r i)
  have pos := G.margin_pos
  have small (i : E) := G.pos.trans_le (G.floor i)
  have nonneg (i : E) : 0 ≤ f i + G.margin := neg_le_iff_add_nonneg.mp (safe i)
  have all : ∑ i, G.p i * (f i + G.margin) = G.margin := by
    unfold Balanced at h
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,G.mass,one_mul]
    rw [show ∑ i, G.p i * f i = 0 from h,zero_add]
  have upper : G.ρ * (f e + G.margin) ≤ G.margin := by
    apply (mul_le_mul_of_nonneg_right (G.floor e) (nonneg e)).trans
    exact (Finset.single_le_sum (f := fun i => G.p i * (f i + G.margin))
      (fun i _ => mul_nonneg (small i).le (nonneg i)) (Finset.mem_univ e)).trans_eq all
  have le : G.ρ ≤ 1 := by
    apply (G.floor e).trans
    rw [← G.mass]
    exact Finset.single_le_sum (f := G.p) (fun i _ => (small i).le) (Finset.mem_univ e)
  have md : G.margin = G.ρ * (1 / (4 * (G.d:ℝ))) := by
    unfold margin
    ring
  change |f e| ≤ _
  apply (mul_le_mul_iff_right₀ G.pos).mp
  rw [← md,← abs_of_pos G.pos,← abs_mul]
  have e₁ := mul_le_mul_of_nonneg_left (nonneg e) G.pos.le
  have e₂ := mul_le_mul_of_nonneg_right le pos.le
  have e₃ := mul_pos G.pos pos
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem diameter_bound (h : G.Balanced U V)
    (safe : ∀ e, -G.margin ≤ U (G.l e) + V (G.r e)) (x y : L ⊕ R) :
    |potential U V x - potential U V y| ≤ 1/4 := by
  obtain ⟨n,hn,w⟩ := G.connected x y
  have hd : 0 < (G.d:ℝ) := by exact_mod_cast G.length
  apply (along (G.edge_bound h safe) w).trans
  calc
    _ ≤ G.d * (1 / (4 * (G.d:ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = 1/4 := by field_simp

theorem compressed (h : G.Balanced U V)
    (safe : ∀ e, -G.margin ≤ U (G.l e) + V (G.r e)) :
    (∀ i j, |U i - U j| ≤ 1/4) ∧ (∀ i j, |V i - V j| ≤ 1/4) := by
  constructor
  · exact fun i j => G.diameter_bound h safe (.inl i) (.inl j)
  · intro i j
    simpa only [potential,neg_sub_neg] using G.diameter_bound h safe (.inr j) (.inr i)

theorem negative (h : G.Balanced U V)
    (spread : (∃ i j, 1/4 < |U i - U j|) ∨ (∃ i j, 1/4 < |V i - V j|)) :
    ∃ e, U (G.l e) + V (G.r e) < -G.margin := by
  by_contra! safe
  obtain ⟨left,right⟩ := G.compressed h safe
  rcases spread with ⟨i,j,z⟩ | ⟨i,j,z⟩
  · exact z.not_ge (left i j)
  · exact z.not_ge (right i j)

end Guards

structure Probe (X : Type) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i = 1

variable [Fintype X] [Fintype J]

def Probe.read (P : Probe X) (U : X → ℝ) : ℝ :=
  ∑ i, P.weight i * U i

theorem Probe.close (P Q : Probe X) {U : X → ℝ}
    (h : ∀ i j, |U i - U j| ≤ 1/4) : |P.read U - Q.read U| ≤ 1/4 := by
  have compare (A B : Probe X) : A.read U - B.read U ≤ 1/4 := by
    have localBound (i : X) : U i - B.read U ≤ 1/4 := by
      calc
        _ = ∑ j, B.weight j * (U i - U j) := by
          simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,B.mass,one_mul,read]
        _ ≤ ∑ j, B.weight j * (1/4) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (abs_le.mp (h i j)).2 (B.nonneg j)
        _ = _ := by rw [← Finset.sum_mul,B.mass,one_mul]
    calc
      _ = ∑ i, A.weight i * (U i - B.read U) := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,A.mass,one_mul,read]
      _ ≤ ∑ i, A.weight i * (1/4) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (localBound i) (A.nonneg i)
      _ = _ := by rw [← Finset.sum_mul,A.mass,one_mul]
  exact abs_le.mpr ⟨by linarith only [compare Q P],compare P Q⟩

def lift (axis : J → X → ℝ) (θ : J → ℝ) (i : X) :=
  ∑ j, θ j * axis j i

omit [Fintype X] in
theorem exchange (w : E → ℝ) (pick : E → X) (axis : J → X → ℝ) (θ : J → ℝ) :
    ∑ i, w i * lift axis θ (pick i) = ∑ j, θ j * ∑ i, w i * axis j (pick i) := by
  simp only [lift,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype X] in
theorem lift_center (w : E → ℝ) (pick : E → X) (axis : J → X → ℝ) (θ : J → ℝ)
    (centers : ∀ j, ∑ i, w i * axis j (pick i) = 0) :
    ∑ i, w i * lift axis θ (pick i) = 0 := by
  rw [exchange]
  simp [centers]

variable [DecidableEq J]

structure Wing (X J : Type) [Fintype X] [DecidableEq J] where
  axis : J → X → ℝ
  a : J → Probe X
  b : J → Probe X
  gap : J → ℝ
  lower : ∀ j, 1 ≤ gap j
  above : J → Finset J
  step : ∀ j, above j = {j} ∨ ∃ k, j ∉ above k ∧ above j = insert j (above k)
  lever : ∀ j k, (a j).read (axis k) - (b j).read (axis k) =
    if k ∈ above j then gap j else 0

namespace Wing

variable (D : Wing X J) (θ : J → ℝ)

theorem read_lift (P : Probe X) :
    P.read (lift D.axis θ) = ∑ k, θ k * P.read (D.axis k) :=
  exchange P.weight id D.axis θ

theorem contrast (j : J) :
    (D.a j).read (lift D.axis θ) - (D.b j).read (lift D.axis θ) =
      (∑ k ∈ D.above j, θ k) * D.gap j := by
  rw [D.read_lift,D.read_lift,← Finset.sum_sub_distrib,Finset.sum_mul]
  simp only [← mul_sub,D.lever,mul_ite,mul_zero,← Finset.sum_filter]
  simp

theorem recover (h : ∀ i k, |lift D.axis θ i - lift D.axis θ k| ≤ 1/4) (j : J) :
    |θ j| ≤ 1/2 := by
  have acc (k : J) : |∑ i ∈ D.above k, θ i| ≤ 1/4 := by
    have t := (D.a k).close (D.b k) h
    rw [D.contrast θ k,abs_mul,abs_of_nonneg (show 0 ≤ D.gap k from
      (by norm_num : (0:ℝ) ≤ 1).trans (D.lower k))] at t
    exact (le_mul_of_one_le_right (abs_nonneg _) (D.lower k)).trans t
  have t := acc j
  rcases D.step j with e | ⟨k,hk,e⟩
  · rw [e,Finset.sum_singleton] at t
    linarith only [t]
  · rw [e,Finset.sum_insert hk] at t
    exact abs_le.mpr ⟨by linarith only [abs_le.mp t,abs_le.mp (acc k)],
      by linarith only [abs_le.mp t,abs_le.mp (acc k)]⟩

end Wing

variable {K : Type} [Fintype K] [DecidableEq K] [Fintype L] [Fintype R]

theorem barrier (G : Guards E L R) (A : Wing L J) (B : Wing R K)
    (α : J → ℝ) (β : K → ℝ)
    (leftMean : ∀ j, ∑ e, G.p e * A.axis j (G.l e) = 0)
    (rightMean : ∀ k, ∑ e, G.p e * B.axis k (G.r e) = 0)
    (wall : (∃ j, 1 ≤ |α j|) ∨ (∃ k, 1 ≤ |β k|)) :
    ∃ e, lift A.axis α (G.l e) + lift B.axis β (G.r e) < -G.margin := by
  have h : G.Balanced (lift A.axis α) (lift B.axis β) := by
    simp only [Guards.Balanced,mul_add,Finset.sum_add_distrib]
    rw [lift_center G.p G.l A.axis α leftMean,lift_center G.p G.r B.axis β rightMean,
      zero_add]
  by_contra! safe
  obtain ⟨l,r⟩ := G.compressed h safe
  rcases wall with ⟨j,hj⟩ | ⟨k,hk⟩
  · linarith only [A.recover α l j,hj]
  · linarith only [B.recover β r k,hk]

#print axioms Guards.negative
#print axioms barrier

end SaddleMount.AcyclicStress
