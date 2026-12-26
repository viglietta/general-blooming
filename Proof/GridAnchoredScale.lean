import GridAnchoredProgram

noncomputable section
namespace PairedInteger.Anchored
open Complexity SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx Grid.Anchored
open FiniteDrawing.Compile.Serial (Computes)
open TriangleTree.Deform
open ExplicitFile (common scalars components scaled_value den_dvd)

def factor (a b c d : V) := common [[(a,b),(c,d)]]

theorem factor_pos (a b c d : V) : 0 < factor a b c d := ExplicitFile.den_pos _

theorem factor_time {X : Type} {s : X → Word} {a b c d : X → V}
    (ha : VecQ s a) (hb : VecQ s b) (hc : VecQ s c) (hd : VecQ s d) :
    Computes s (fun x => digits (factor (a x) (b x) (c x) (d x))) :=
  common_bits (m:=fun x => [[(a x,b x),(c x,d x)]])
    (((ha.pair hb).pair ((hc.pair hd).pair (Computes.const s []))).pair (Computes.const s []))

theorem scaled_lift (D : ℕ) (x : V) : lift ((D:ℚ) • x) = (D:ℝ) • lift x := by
  ext <;> simp [lift]

theorem scaled_on {D : ℕ} {x : V} (hx : ∀ i ∈ components x, i.den ∣ D) :
    On 0 ((D:ℝ) • lift x) := by
  let v := fun i => ExplicitFile.scaled D i
  have e (i) (h : i ∈ components x) : (v i:ℝ) = (D:ℝ) * i := scaled_value (hx i h)
  have t : lift (Grid.grid 0 (v x.1,v x.2.1,v x.2.2)) = (D:ℝ) • lift x := by
    simp only [Grid.lift_grid,Grid.integerLift,EffectivePlane.step,pow_zero,div_one,one_smul]
    exact Prod.ext (e _ (by simp [components]))
      (Prod.ext (e _ (by simp [components])) (e _ (by simp [components])))
  rw [← t]
  exact on_grid le_rfl _

variable {α : Type} {a b c d : α} {f : α → V} {D e B p : ℕ}

theorem factor_on (a b c d : V) :
    let D := factor a b c d
    On 0 ((D:ℝ) • lift a) ∧ On 0 ((D:ℝ) • lift b) ∧
    On 0 ((D:ℝ) • lift c) ∧ On 0 ((D:ℝ) • lift d) := by
  have ha := ExplicitFile.member (f:=[[(a,b),(c,d)]]) (r:=[(a,b),(c,d)]) (e:=(a,b))
    (List.mem_cons_self ..) (List.mem_cons_self ..)
  have hb := ExplicitFile.member (f:=[[(a,b),(c,d)]]) (r:=[(a,b),(c,d)]) (e:=(c,d))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨scaled_on (fun i hi => den_dvd (ha i (List.mem_append_left _ hi))),
    scaled_on (fun i hi => den_dvd (ha i (List.mem_append_right _ hi))),
    scaled_on (fun i hi => den_dvd (hb i (List.mem_append_left _ hi))),
    scaled_on (fun i hi => den_dvd (hb i (List.mem_append_right _ hi)))⟩

theorem frame_scale (h : Four.test (lift ∘ f) (a,b,c,d) ≠ 0) :
    let S := factor (f a) (f b) (f c) (f d)
    Frame 0 (fun i => (S:ℝ) • lift (f i)) a b c d := by
  intro S
  have u : 0 < S := factor_pos _ _ _ _
  obtain ⟨p,q,r,s⟩ := factor_on (f a) (f b) (f c) (f d)
  refine ⟨?_,p,q,r,s⟩
  change Four.test (fun i => (S:ℝ) • (lift ∘ f) i) (a,b,c,d) ≠ 0
  rw [Grid.four_dilation]
  exact mul_ne_zero (pow_pos (by exact_mod_cast u : (0:ℝ) < S) 3).ne' h

theorem scaled_extent {x : R} {L : ℕ} (h : ‖x‖ ≤ (2:ℝ)^B) (d : D ≤ 2^L) :
    ‖(D:ℝ) • x‖ ≤ (2:ℝ)^(B+L) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_add,mul_comm]
  exact mul_le_mul h (by exact_mod_cast d) (by positivity) (by positivity)

theorem descaled {q : α → V} (u : 0 < D)
    (r : Grid.Robust e B p (fun i => (D:ℝ) • lift (f i)) q) :
    let z := fun i => (D:ℚ)⁻¹ • q i
    let j := (digits D).length
    (∀ i, dist (lift (z i)) (lift (f i)) < EffectivePlane.step e) ∧
      Grid.margin (p+j) z ∧ (∀ i l, i ≠ l →
        EffectivePlane.step (p+j)^2 ≤ len (lift (z i)-lift (z l))) := by
  intro z j
  have hd : 0 < (D:ℝ) := by exact_mod_cast u
  have t (i) : lift (z i) = (D:ℝ)⁻¹ • lift (q i) := by
    ext <;> simp [lift,z]
  have v : EffectivePlane.step j ≤ (D:ℝ)⁻¹ := by
    rw [EffectivePlane.step,one_div]
    have bound : (D:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (below (x:=D) le_rfl)
    simpa only [one_div] using one_div_le_one_div_of_le hd bound
  have pos := (step_pos _).trans_le v
  have step_add (a : ℕ) : EffectivePlane.step (a*(p+j)) =
      EffectivePlane.step j ^ a * EffectivePlane.step (a*p) := by
    simp only [EffectivePlane.step,Nat.mul_add,pow_add,one_div,Nat.mul_comm a j,pow_mul _ j a]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i
    have small : (D:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast u)
    rw [t,dist_eq_norm,show (D:ℝ)⁻¹ • lift (q i)-lift (f i) =
      (D:ℝ)⁻¹ • (lift (q i) - (D:ℝ) • lift (f i)) by
        rw [smul_sub,inv_smul_smul₀ hd.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos pos,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg small).trans_lt (r.close i)
  · intro l h
    rw [funext t,Grid.four_dilation,abs_mul,abs_of_pos (pow_pos pos _),step_add]
    exact mul_le_mul (pow_le_pow_left₀ (step_pos _).le v _) (r.clear l h)
      (step_pos _).le (by positivity)
  · intro i l h
    rw [t,t,←smul_sub,len_smul,Quant.step_split,mul_comm,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (step_pos _).le v _) (r.separation i l h)
      (sq_nonneg _) (by positivity)

#print axioms frame_scale
#print axioms descaled
end PairedInteger.Anchored
end
