import SolverSweepPolynomialGap

namespace Bridge.Workspace.Extremum
open FiniteDrawing.FiniteZero Filter Topology Set
open FiniteDrawing.FiniteZero.Thom
noncomputable section

def ValueGap (V : ℝ → ℝ → Prop) (a : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 a, ∀ v, V t v → v ≠ 0 → r ≤ |v|

variable {V W : ℝ → ℝ → Prop} {a : ℝ}

theorem ValueGap.mono (h : ValueGap V a)
    (sub : ∀ᶠ t in 𝓝 a, ∀ v, W t v → V t v) : ValueGap W a := by
  obtain ⟨r,hr,bound⟩ := h
  refine ⟨r,hr,?_⟩
  filter_upwards [bound,sub] with t lt inc
  exact fun v hv => lt v (inc v hv)

theorem zero_everywhere {I : Set ℝ} {F : ℝ → ℝ}
    (conn : IsPreconnected I) (cf : ContinuousOn F I)
    (gap : ∀ t ∈ I, ValueGap V t) (mem : ∀ t ∈ I, V t (F t))
    (ha : a ∈ I) (za : F a = 0) : ∀ b ∈ I, F b = 0 := by
  have c := cf.comp_continuous continuous_subtypeVal (fun z : I => z.property)
  have cl : IsClopen {z : I | F z.val = 0} := by
    refine ⟨isClosed_eq c continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz
    obtain ⟨r,pos,near⟩ := gap _ z.property
    have small : ∀ᶠ u : I in 𝓝 z, |F u.val| < r :=
      c.abs.continuousAt.eventually (gt_mem_nhds (by
        change |F z.val| < r
        rw [show F z.val = 0 from hz,abs_zero]
        exact pos))
    filter_upwards [small,(continuous_subtypeVal.tendsto z).eventually near] with u lt sep
    exact by_contra fun ne => lt.not_ge (sep _ (mem _ u.property) ne)
  intro b hb
  have hit : b ∈ connectedComponentIn I a := conn.subset_connectedComponentIn ha Subset.rfl hb
  rw [connectedComponentIn_eq_image ha] at hit
  obtain ⟨z,hz,rfl⟩ := hit
  exact cl.connectedComponent_subset (show (⟨a,ha⟩ : I) ∈ _ from za) hz

theorem ValueGap.scaled {A : ℝ → ℝ} {p : ℕ}
    (gap : ValueGap V a) (ca : ContinuousAt A a) (nz : A a ≠ 0)
    (law : ∀ᶠ t in 𝓝 a, ∀ v, W t v → ∃ z, V t z ∧ z^p = A t^p * v) :
    ValueGap W a := by
  obtain ⟨δ,pos,sep⟩ := gap
  have c : ContinuousAt (fun w : ℝ × ℝ => |A w.1^p * w.2|) (a,0) :=
    (((ca.comp continuous_fst.continuousAt).pow p).mul continuous_snd.continuousAt).abs
  have small : ∀ᶠ w : ℝ × ℝ in 𝓝 (a,0), |A w.1^p * w.2| < δ^p :=
    c.eventually (gt_mem_nhds (by simpa using pow_pos pos p))
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr,sep,law,ca.eventually_ne nz] with t ht bound eq live
  intro v hv nv
  obtain ⟨z,hz,e⟩ := eq _ hv
  by_contra! lt
  have h : |A t^p * v| < δ^p := inside (show (t,v) ∈ Metric.ball (a,0) r by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ht,by simpa [Real.dist_eq] using lt⟩)
  rw [← e,abs_pow] at h
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have nonzero : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero _ live) nv (e.symm.trans (zero_pow hp))
  exact h.not_ge (pow_le_pow_left₀ pos.le (bound _ hz nonzero) p)

variable {N M b : ℕ} {g : ℕ → ℕ → ℝ}

def FirstRow (M : ℕ) (g : ℕ → ℕ → ℝ) (b : ℕ) : Prop :=
  (∀ j < b, ∀ i ≤ M, g j i = 0) ∧ (∃ i ≤ M, g b i ≠ 0)

theorem first_row (nz : ∃ j ≤ N, ∃ i ≤ M, g j i ≠ 0) :
    ∃ b ≤ N, FirstRow M g b := by
  classical
  let b := Nat.find nz
  have hb := Nat.find_spec nz
  refine ⟨b,hb.1,?_,hb.2⟩
  intro j hj i hi
  by_contra ne
  exact hj.not_ge (Nat.find_min' nz ⟨hj.le.trans hb.1,i,hi,ne⟩)

theorem two_signed_gap (hb : b ≤ N) (lo : ∀ j < b, ∀ i ≤ M, g j i = 0)
    (live : value M (g b) a ≠ 0) :
    ValueGap (fun t z => twoValue N M g t z = 0) a := by
  let h (j i : ℕ) := (-1 : ℝ)^j * g j i
  have row (j : ℕ) (t : ℝ) : value M (h j) t = (-1 : ℝ)^j * value M (g j) t := by
    simp only [value,h,Finset.mul_sum,mul_assoc]
  have reflect (t z : ℝ) : twoValue N M h t z = twoValue N M g t (-z) := by
    unfold twoValue
    apply Finset.sum_congr rfl
    intro j _
    simp only [row,show -z = -1*z by ring,mul_pow]
    ring
  have low (j) (hj : j < b) (i) (hi : i ≤ M) : h j i = 0 := by simp [h,lo j hj i hi]
  have good : value M (h b) a ≠ 0 := by rw [row]; exact mul_ne_zero (by simp) live
  obtain ⟨r,hr,right⟩ := Sweep.two_gap_at hb lo live
  obtain ⟨s,hs,left⟩ := Sweep.two_gap_at hb low good
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [right,left] with t rpos lpos
  intro z eq ne
  by_contra! lt
  rcases lt_or_gt_of_ne ne with small|large
  · rw [abs_of_neg small] at lt
    apply lpos (-z) (neg_pos.mpr small) (lt_min_iff.mp lt).2
    rwa [reflect,neg_neg]
  · rw [abs_of_pos large] at lt
    exact rpos _ large (lt_min_iff.mp lt).1 eq

variable {A : ℝ → ℝ} {p : ℕ}

theorem scaled_gap (hb : b ≤ N) (lo : ∀ j < b, ∀ i ≤ M, g j i = 0)
    (live : value M (g b) a ≠ 0) (ca : ContinuousAt A a) (nz : A a ≠ 0)
    (p : ℕ) :
    ValueGap (fun t v => ∃ z, twoValue N M g t z = 0 ∧ z^p = A t^p * v) a :=
  (two_signed_gap hb lo live).scaled (p:=p) ca nz (Eventually.of_forall fun _ _ hv => hv)

theorem scaled_cuts (nz : ∃ j ≤ N, ∃ i ≤ M, g j i ≠ 0)
    (A : ℝ → ℝ) (p : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ M ∧ ∀ t ∉ E, ContinuousAt A t → A t ≠ 0 →
      ValueGap (fun u v => ∃ z, twoValue N M g u z = 0 ∧ z^p = A u^p * v) t := by
  obtain ⟨b,hb,lo,good⟩ := first_row nz
  have roots := root_count (d:=M) (f:=g b) good
  exact ⟨_,roots.1,roots.2,fun _ h ca ne => scaled_gap hb lo h ca ne p⟩

theorem test_gap {X : Type} {root : ℝ → X → Prop} {test : ℝ → X → ℝ}
    (hb : b ≤ N) (lo : ∀ j < b, ∀ i ≤ M, g j i = 0)
    (live : value M (g b) a ≠ 0) (ca : ContinuousAt A a) (nz : A a ≠ 0)
    (law : ∀ᶠ t in 𝓝 a, ∀ y, root t y →
      ∃ z, twoValue N M g t z = 0 ∧ z^p = A t^p * test t y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 a, ∀ y, root t y → test t y ≠ 0 → r ≤ |test t y| := by
  obtain ⟨r,pos,sep⟩ := scaled_gap hb lo live ca nz p
  refine ⟨r,pos,?_⟩
  filter_upwards [law,sep] with t ht bound
  exact fun y hy => bound _ (ht y hy)

theorem test_zero {X : Type} {I : Set ℝ} {root : ℝ → X → Prop} {test : ℝ → X → ℝ}
    {F : ℝ → ℝ} (conn : IsPreconnected I) (cf : ContinuousOn F I)
    (gap : ∀ a ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 a, ∀ y, root t y →
      test t y ≠ 0 → r ≤ |test t y|)
    (mem : ∀ t ∈ I, ∃ y, root t y ∧ test t y = F t)
    (ha : a ∈ I) (za : F a = 0) : ∀ b ∈ I, F b = 0 := by
  refine zero_everywhere (V:=fun t v => ∃ y, root t y ∧ test t y = v) conn cf ?_ mem ha za
  intro x hx
  obtain ⟨r,pos,sep⟩ := gap x hx
  refine ⟨r,pos,?_⟩
  filter_upwards [sep] with t ht
  rintro _ ⟨y,hy,rfl⟩
  exact ht _ hy

#print axioms test_zero
#print axioms test_gap
#print axioms scaled_cuts

end
end Bridge.Workspace.Extremum
