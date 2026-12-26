import DividerMotionCap
import DividerMotionPair
import DividerMotionDrawing
import ShellReferenceMirror

noncomputable section
namespace SaddleShell.DividerMotion
open Set
open scoped Classical
variable {ι : Type} {i j k : ι} {R : Blueprint ι} {P : Point} {x : ℝ}

structure Hut where
  ref : Ports Unit
  base : ℝ → ℝ
  cont : Continuous base

namespace Hut
variable (A : Hut)
def a := A.ref.a ()
def b := A.ref.b ()
def band := Icc A.a A.b
def interior := Ioo A.a A.b
def top (x : ℝ) := A.base x + A.ref.tent () x
def block := {P : Point | P.1 ∈ A.band ∧ P.2.1 ∈ Icc (A.base P.1) (A.top P.1) ∧
  P.2.2 ∈ UnitRange}
def normal (P : Point) : Point := (P.1,1+(P.2.1-A.base P.1),P.2.2)

theorem zero {x : ℝ} (hx : x ∉ A.interior) : A.top x = A.base x := by
  have h := le_antisymm (not_lt.mp ((A.ref.tent_pos (i:=()) (x:=x)).not.mpr hx))
    (A.ref.tent_nonneg () x)
  rw [top,h,add_zero]

theorem gap (x : ℝ) : A.base x < A.top x ↔ x ∈ A.interior :=
  (lt_add_iff_pos_right _).trans A.ref.tent_pos

theorem below (x : ℝ) : A.base x ≤ A.top x :=
  le_add_of_nonneg_right (A.ref.tent_nonneg () x)

theorem continuous : Continuous A.top := A.cont.add (A.ref.tent_continuous ())

theorem closed : IsClosed A.block := by
  have hx : Continuous (fun P : Point => P.1) := continuous_fst
  have hy : Continuous (fun P : Point => P.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun P : Point => P.2.2) := continuous_snd.comp continuous_snd
  exact (isClosed_Icc.preimage hx).inter (((isClosed_le (A.cont.comp hx) hy).inter
    (isClosed_le hy (A.continuous.comp hx))).inter (isClosed_Icc.preimage hz))

theorem normal_cont : Continuous A.normal := by
  have hc := A.cont
  unfold normal
  fun_prop

theorem normal_bij : BijOn A.normal A.block (A.ref.block (some ())) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y,z⟩ ⟨hx,⟨h1,h2⟩,hz⟩
    exact ⟨hx,⟨by simp only [normal]; linarith,
      by simp only [normal]; unfold top at h2; linarith⟩,hz⟩
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ he
    simp only [normal,Prod.mk.injEq] at he
    obtain ⟨rfl,h,rfl⟩ := he
    exact Prod.ext rfl (Prod.ext (by linarith) rfl)
  · rintro ⟨x,y,z⟩ ⟨hx,⟨h1,h2⟩,hz⟩
    refine ⟨(x,y-1+A.base x,z),⟨hx,⟨?_,?_⟩,hz⟩,?_⟩
    · linarith
    · unfold top
      linarith
    · simp [normal]

def first : Hut where
  ref := ⟨fun _ => 1/4,fun _ => 3/4,by intros; norm_num,by intros; norm_num,
    by intros; norm_num,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  base _ := 0
  cont := continuous_const
end Hut

namespace Blueprint
variable (R)
def rank (i : ι) := (R.path i).length
theorem rank_hub : R.rank R.hub = 0 := by simp [rank,R.root]
theorem rank_edge (e : R.edge i j) : R.rank j = R.rank i + 1 := by
  simp [rank,R.path_eq _ _ e]
theorem ne_edge (e : R.edge i j) : i ≠ j := by
  rintro rfl
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (R.rank_edge e)
theorem no_hub (e : R.edge i j) : j ≠ R.hub := by
  rintro rfl
  have a := R.rank_edge e
  rw [R.rank_hub] at a
  omega
theorem origin (hi : R.rank i = 0) : i = R.hub := by
  by_contra he
  obtain ⟨j,e⟩ := R.parent i he
  have a := R.rank_edge e
  omega

theorem ascend {p : ι → Prop} (hz : p R.hub)
    (step : ∀ i j, R.edge i j → p i → p j) : ∀ i, p i := by
  intro i
  by_cases h : i = R.hub
  · exact h ▸ hz
  obtain ⟨j,e⟩ := R.parent i h
  exact step _ _ e (ascend hz step j)
termination_by i => R.rank i
decreasing_by rw [R.rank_edge e]; omega
end Blueprint

structure Tower (R : Blueprint ι) where
  span : ι → Hut
  hub : span R.hub = Hut.first
  rise : ∀ i j, R.edge i j → (span j).base = (span i).top
  nested : ∀ i j, R.edge i j → (span j).band ⊆ (span i).interior
  siblings : ∀ i j k, R.edge i j → R.edge i k →
    ∀ x ∈ (span j).band, x ∈ (span k).band → j = k

namespace Tower
variable (A : Tower R)

theorem root_base (x : ℝ) : (A.span R.hub).base x = 0 := by rw [A.hub]; rfl

theorem touch (e : R.edge i j) (hx : x ∈ (A.span j).band) :
    (A.span i).base x < (A.span j).base x := by
  rw [A.rise _ _ e]
  exact ((A.span i).gap x).mpr (A.nested _ _ e hx)

theorem nonneg (i : ι) (x : ℝ) : 0 ≤ (A.span i).base x := by
  refine R.ascend (p := fun j => 0 ≤ (A.span j).base x) (A.root_base x).ge ?_ i
  intro j k e h
  rw [A.rise _ _ e]
  exact h.trans ((A.span j).below x)

theorem ground (hx : x ∈ (A.span i).band) :
    (A.span i).base x = 0 ↔ i = R.hub := by
  refine ⟨fun hz => ?_,by rintro rfl; exact A.root_base x⟩
  by_contra hi
  obtain ⟨j,e⟩ := R.parent i hi
  exact ((A.nonneg _ _).trans_lt (A.touch e hx)).ne' hz

theorem inside (i : ι) : (A.span i).band ⊆ Icc (1/4:ℝ) (3/4) := by
  refine R.ascend (p := fun j => (A.span j).band ⊆ Icc (1/4:ℝ) (3/4)) ?_ ?_ i
  · rw [A.hub]; exact Subset.rfl
  exact fun a b e h => (A.nested _ _ e).trans (Ioo_subset_Icc_self.trans h)

theorem unique {i j : ι} (hi : x ∈ (A.span i).band) (hj : x ∈ (A.span j).band)
    (h : R.rank i = R.rank j) : i = j := by
  by_cases a : i = R.hub
  · exact a.trans (R.origin (h.symm.trans (a ▸ R.rank_hub))).symm
  have b : j ≠ R.hub := fun e => a (R.origin (h.trans (e ▸ R.rank_hub)))
  obtain ⟨u,hu⟩ := R.parent i a
  obtain ⟨v,hv⟩ := R.parent j b
  have h' := unique (i := u) (j := v)
    (Ioo_subset_Icc_self (A.nested _ _ hu hi))
    (Ioo_subset_Icc_self (A.nested _ _ hv hj))
    (by rw [R.rank_edge hu,R.rank_edge hv] at h; omega)
  subst v
  exact A.siblings _ _ _ hu hv _ hi hj
termination_by R.rank i
decreasing_by rw [R.rank_edge hu]; omega

theorem chain {i j : ι} (hi : x ∈ (A.span i).band) (hj : x ∈ (A.span j).band)
    (h : R.rank i < R.rank j) :
    (A.span i).top x ≤ (A.span j).base x ∧
    ((A.span i).top x = (A.span j).base x → R.edge i j) ∧
    ∃ k, R.edge i k ∧ x ∈ (A.span k).band ∧ (A.span k).top x ≤ (A.span j).top x ∧
      (k = j ∨ x ∈ (A.span k).interior) := by
  obtain ⟨v,e⟩ := R.parent j (by rintro rfl; rw [R.rank_hub] at h; omega)
  have hv := A.nested _ _ e hj
  rw [R.rank_edge e] at h
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|h'
  · obtain ⟨hl,_,k,hk,hx,hm,hb⟩ := chain hi (Ioo_subset_Icc_self hv) h'
    have lt := hl.trans_lt (A.touch e hj)
    exact ⟨lt.le,fun eq => (lt.ne eq).elim,k,hk,hx,
      hm.trans (by rw [← A.rise _ _ e]; exact (A.span _).below x),
      .inr (hb.elim (fun eq => eq ▸ hv) id)⟩
  obtain rfl := A.unique hi (Ioo_subset_Icc_self hv) h'
  rw [A.rise _ _ e]
  exact ⟨le_rfl,fun _ => e,_,e,hj,le_rfl,.inl rfl⟩
termination_by R.rank j
decreasing_by rw [R.rank_edge e]; omega

theorem overlap (h : i ≠ j) (hi : P ∈ (A.span i).block) (hj : P ∈ (A.span j).block) :
    R.edge i j ∨ R.edge j i := by
  rcases lt_trichotomy (R.rank i) (R.rank j) with a|a|a
  · exact .inl ((A.chain hi.1 hj.1 a).2.1 (le_antisymm (A.chain hi.1 hj.1 a).1
      (hj.2.1.1.trans hi.2.1.2)))
  · exact (h (A.unique hi.1 hj.1 a)).elim
  exact .inr ((A.chain hj.1 hi.1 a).2.1 (le_antisymm (A.chain hj.1 hi.1 a).1
    (hi.2.1.1.trans hj.2.1.2)))

end Tower
#print axioms Tower.overlap
end SaddleShell.DividerMotion
