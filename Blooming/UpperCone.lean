import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

noncomputable section
namespace BloomUpper

variable {ι : Type}

abbrev State (ι : Type) := ι → ℝ

def unpack (p : State ι × ℝ) : State ι := fun i => p.1 i / (1-p.2)
def cone (S T : Set (State ι)) : Set (State ι × ℝ) := {p |
  (p.2 = 0 ∧ p.1 ∈ S) ∨ (0 < p.2 ∧ p.2 < 1 ∧ unpack p ∈ S ∧ unpack p ∈ T) ∨
  (p.2 = 1 ∧ p.1 = 0)}

theorem first_half {h : ℝ → ℝ} (hc : Continuous h) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, h w = 1/2 ∧ ∀ t ∈ Set.Icc (0:ℝ) w, h t ≤ 1/2 := by
  let A := Set.Icc (0:ℝ) 1 ∩ {x | h x = 1/2}
  have compact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have ne : A.Nonempty := by
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show (1:ℝ)/2 ∈ Set.Icc (h 0) (h 1) by rw [h0,h1]; constructor <;> norm_num)
    exact ⟨t,ht,eq⟩
  obtain ⟨w,hw,mn⟩ := compact.exists_isLeast ne
  have eq : h w = 1/2 := hw.2
  refine ⟨w,hw.1,eq,?_⟩
  rintro t ⟨lo,hi⟩
  by_contra! bad
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc lo hc.continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (h 0) (h t) from ⟨by linarith,bad.le⟩)
  have wx : w ≤ x := mn (show x ∈ A from ⟨⟨hx.1,hx.2.trans (hi.trans hw.1.2)⟩,hx'⟩)
  exact (ne_of_gt bad) ((congrArg h (hi.antisymm (wx.trans hx.2))).trans eq)

theorem cone_iff (S T : Set (State ι)) (x : State ι) :
    JoinedIn (cone S T) (x,0) (0,1) ↔ ∃ y ∈ T, JoinedIn S x y := by
  constructor
  · rintro ⟨p,hp⟩
    let h := fun t : ℝ => (p.extend t).2
    obtain ⟨w,hw,he,before⟩ := first_half (h := h) (by unfold h; fun_prop)
      (by simp [h]) (by simp [h])
    have all : ∀ t ∈ Set.Icc (0:ℝ) w, p.extend t ∈ cone S T := by
      rintro t ⟨lo,hi⟩
      have tm : t ∈ Set.Icc (0:ℝ) 1 := ⟨lo,hi.trans hw.2⟩
      rw [p.extend_apply tm]
      exact hp _
    have he' : (p.extend w).2 = 1/2 := he
    have goal : unpack (p.extend w) ∈ T := by
      rcases all w ⟨hw.1,le_rfl⟩ with ⟨a,_⟩ | ⟨_,_,_,b⟩ | ⟨a,_⟩
      · linarith
      · exact b
      · linarith
    have inRange {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : w*t ∈ Set.Icc (0:ℝ) w :=
      ⟨mul_nonneg hw.1 ht.1,mul_le_of_le_one_right hw.1 ht.2⟩
    have small {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
        (p.extend (w*t)).2 ≤ 1/2 := before _ (inRange ht)
    refine ⟨_,goal,JoinedIn.ofLine (f := fun t => unpack (p.extend (w*t))) ?_ ?_ ?_ ?_⟩
    · apply continuousOn_pi.mpr
      intro i
      unfold unpack
      have hn : ContinuousOn (fun t => (p.extend (w*t)).1 i) unitInterval := by fun_prop
      have hd : ContinuousOn (fun t => 1-(p.extend (w*t)).2) unitInterval := by fun_prop
      exact hn.div hd (fun t ht => by linarith [small ht])
    · ext i; simp [unpack]
    · simp
    · rintro _ ⟨t,ht,rfl⟩
      rcases all _ (inRange ht) with ⟨a,b⟩ | ⟨_,_,b,_⟩ | ⟨a,_⟩
      · have e : unpack (p.extend (w*t)) = (p.extend (w*t)).1 := by ext i; simp [unpack,a]
        change unpack (p.extend (w*t)) ∈ S
        rw [e]
        exact b
      · exact b
      · linarith [small ht]
  · rintro ⟨y,hy,reach⟩
    have base : JoinedIn (cone S T) (x,0) (y,0) := by
      apply (reach.map (f := fun z => (z,(0:ℝ))) (by fun_prop)).mono
      rintro _ ⟨z,hz,rfl⟩
      exact Or.inl ⟨rfl,hz⟩
    apply base.trans
    apply JoinedIn.ofLine (f := fun t => ((fun i => (1-t)*y i),t))
    · fun_prop
    · simp
    · simp; rfl
    · rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
      rcases ht.eq_or_lt with e|gt
      · subst t
        exact Or.inl ⟨rfl,by simpa using reach.target_mem⟩
      rcases ht'.eq_or_lt with e|lt
      · subst t
        exact Or.inr (Or.inr ⟨rfl,by simp; rfl⟩)
      have eq : unpack ((fun i => (1-t)*y i),t) = y := by
        ext i
        exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr lt.ne')
      refine Or.inr (Or.inl ⟨gt,lt,?_⟩)
      rw [eq]
      exact ⟨reach.target_mem,hy⟩

#print axioms BloomUpper.cone_iff

end BloomUpper
