import ShellPath

namespace SaddleShell
noncomputable section
namespace Panel

variable {ι : Type*} {L : ι → Side} {μ t τ : ℝ} {B : Option ι}
  {P Q : Point} {m n : Option ι} {i : ι}

def Bridge (L : ι → Side) (B : Option ι) : Prop :=
  ∀ j, B = some j → 0 < (L j).shift ∧ ∀ i, (L i).shift ≤ (L j).shift

def Material (L : ι → Side) (B : Option ι) (P : Point) : Option ι → Prop
  | none => (P ∈ cell L ∧ (P.2.2 = 0 ∨ P.2.2 = 1)) ∨
      ∃ j, B = some j ∧ OnSide L j P.1 P.2.1 P.2.2
  | some i => OnSide L i P.1 P.2.1 P.2.2 ∧ 0 < (L i).shift ∧ B ≠ some i

def trace (L : ι → Side) (t : ℝ) (P : Point) (m : Option ι) (τ : ℝ) : Point :=
  match m with
  | none => placed t P
  | some i => pose (L i) t τ P

theorem trace_continuous (L : ι → Side) (t : ℝ) (P : Point) (m : Option ι) :
    Continuous (trace L t P m) := by
  cases m with
  | none => exact continuous_const
  | some i => exact pose_continuous _ _ _

theorem trace_rigid (hP : Material L B P m) (hQ : Material L B Q m)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    sqDist (trace L t P m τ) (trace L t Q m τ) = sqDist (placed t P) (placed t Q) := by
  cases m with
  | none => rfl
  | some i => exact pose_rigid (I := L i) hP.1.2 hQ.1.2 t hτ

theorem trace_start (hP : Material L B P m) (t : ℝ) :
    trace L t P m 1 = placed t P := by
  cases m with
  | none => rfl
  | some i => exact pose_start (I := L i) hP.2.1 P t

theorem same_place (ht : 0 < t) (h : placed t P = placed t Q) : P = Q := by
  obtain ⟨x,y,p⟩ := P
  obtain ⟨z,w,q⟩ := Q
  simp only [placed,Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (mul_right_cancel₀ ht.ne' h.2.2))

theorem trace_same (hP : Material L B P m) (hQ : Material L B Q m)
    (ht : 0 < t) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (h : trace L t P m τ = trace L t Q m τ) : P = Q := by
  have he := trace_rigid hP hQ hτ t
  rw [h] at he
  apply same_place ht
  generalize placed t P = A, placed t Q = C at he ⊢
  unfold sqDist at he
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have h1 := sq_nonneg (A.1-C.1)
  have h2 := sq_nonneg (A.2.1-C.2.1)
  have h3 := sq_nonneg (A.2.2-C.2.2)
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

theorem strip_fixed_contact (F : Panel L μ) (hb : Bridge L B)
    (hP : Material L B P (some i)) (hQ : Material L B Q none)
    (ht : 0 < t) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (h : trace L t P (some i) τ = trace L t Q none τ) : P = Q ∧ P.2.2 = 0 := by
  obtain ⟨x,y,p⟩ := P
  obtain ⟨z,w,q⟩ := Q
  obtain ⟨hi,hI,hn⟩ := hP
  change pose (L i) t τ (x,y,p) = (z,w,q*t) at h
  rcases hQ with ⟨hc,hq⟩ | ⟨j,hj,hs⟩
  · obtain ⟨h1,h2⟩ := pose_bases hi hI ht hτ (z := z) (w := w)
    change q = 0 ∨ q = 1 at hq
    rcases hq with rfl|rfl
    · rw [zero_mul] at h
      obtain ⟨rfl,rfl,rfl⟩ := h2 hc h
      exact ⟨rfl,rfl⟩
    rw [one_mul] at h
    rw [h] at h1
    exact (lt_irrefl t h1).elim
  have hne : i ≠ j := by rintro rfl; contradiction
  have hxy := congrArg (fun Z : Point => (Z.1,Z.2.1)) h
  have he : push (L i).a (L i).b (gain (L i).shift t τ) p x y =
      push (L j).a (L j).b 0 q z w := by
    simpa [push,pose] using hxy
  obtain ⟨rfl,rfl,hzw,_⟩ := F.opening hne hi hs hI (hb j hj).1 ht hτ
    (Or.inr ⟨rfl,(hb j hj).2 i⟩) he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hzw
  exact ⟨rfl,rfl⟩

theorem trace_contact (F : Panel L μ) (hb : Bridge L B)
    (hP : Material L B P m) (hQ : Material L B Q n)
    (ht : 0 < t) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (h : trace L t P m τ = trace L t Q n τ) : P = Q ∧ (m = n ∨ P.2.2 = 0) := by
  by_cases he : m = n
  · subst n
    exact ⟨trace_same hP hQ ht ⟨hτ.1,hτ.2.le⟩ h,Or.inl rfl⟩
  cases m with
  | none =>
    cases n with
    | none => contradiction
    | some j =>
      obtain ⟨rfl,h0⟩ := F.strip_fixed_contact hb hQ hP ht hτ h.symm
      exact ⟨rfl,Or.inr h0⟩
  | some i =>
    cases n with
    | none =>
      obtain ⟨rfl,h0⟩ := F.strip_fixed_contact hb hP hQ ht hτ h
      exact ⟨rfl,Or.inr h0⟩
    | some j =>
      obtain ⟨x,y,p⟩ := P
      obtain ⟨z,w,q⟩ := Q
      have hne : i ≠ j := fun hij => he (congrArg some hij)
      have hxy := congrArg (fun Z : Point => (Z.1,Z.2.1)) h
      obtain ⟨rfl,rfl,hzw,_⟩ := F.opening hne hP.1 hQ.1 hP.2.1 hQ.2.1 ht hτ
        (Or.inl rfl) hxy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hzw
      exact ⟨rfl,Or.inr rfl⟩

theorem trace_monotone (F : Panel L μ) (hb : Bridge L B)
    (hP : Material L B P m) (hQ : Material L B Q n)
    (ht : 0 < t) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (h : trace L t P m τ = trace L t Q n τ) :
    P = Q ∧ ∀ u ∈ Set.Icc τ (1:ℝ), trace L t P m u = trace L t Q n u := by
  rcases hτ.2.eq_or_lt with he | he
  · subst τ
    have hh := h
    rw [trace_start hP,trace_start hQ] at hh
    exact ⟨same_place ht hh,fun u hu => (le_antisymm hu.2 hu.1).symm ▸ h⟩
  obtain ⟨rfl,h'⟩ := F.trace_contact hb hP hQ ht ⟨hτ.1,he⟩ h
  refine ⟨rfl,fun u _ => ?_⟩
  rcases h' with rfl | hp
  · rfl
  obtain ⟨x,y,p⟩ := P
  change p = 0 at hp
  subst p
  cases m <;> cases n <;> simp [trace,pose_fixed,placed]

theorem trace_wedge (hP : Material L B P m) (ht : 0 < t)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) (j : ι)
    (hsize : ∀ i, 0 < (L i).shift → t^2 < (L i).shift * (-(L j).shift)) :
    Wedge (L j) t P (trace L t P m τ) := by
  cases m with
  | none =>
    apply fixed_wedge _ ht
    rcases hP with ⟨hc,_⟩ | ⟨_,_,hi⟩
    · exact hc
    · exact hi.1
  | some i => exact moving_wedge hP.1 hP.2.1 ht hτ (hsize i hP.2.1)

end Panel
end
end SaddleShell
