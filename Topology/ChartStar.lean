import SurfaceReverse
import SurfaceMates
import SurfaceFan
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace SurfaceExact.Chart
open Set
open scoped Classical
set_option maxHeartbeats 750000

variable {V E F X : Type} {ends : E → Finset V} {sides : E → Finset F}
variable [TopologicalSpace X] {W : Set X}

def value (i : Node V E F) (u : R3) : ℝ :=
  match i with
  | .inl _ => u.1
  | .inr (.inl _) => u.2.1
  | .inr (.inr _) => u.2.2

def peak (i : Node V E F) : R3 :=
  match i with
  | .inl _ => (1,0,0)
  | .inr (.inl _) => (0,1,0)
  | .inr (.inr _) => (0,0,1)

theorem good_peak (i : Node V E F) : valid (peak i) ∧ 0 < value i (peak i) := by
  rcases i with a|(b|d) <;> norm_num [valid,peak,value]

theorem center_positive (i : Node V E F) : 0 < value i (1/3,1/3,1/3) := by
  rcases i with a|(b|d) <;> norm_num [value]

theorem continuous_value (i : Node V E F) : Continuous (value i) := by
  rcases i with a|(b|d)
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

theorem compact_domain : IsCompact {u | valid u} := by
  refine (isCompact_Icc (a := ((0,0,0) : R3)) (b := (1,1,1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd.fst).inter
        ((isClosed_le continuous_const continuous_snd.snd).inter
          (isClosed_eq ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd)
            continuous_const)))
  · rintro u ⟨h,k,l,m⟩
    exact ⟨⟨h,k,l⟩,by exact ⟨show u.1 ≤ 1 by linarith,
      show u.2.1 ≤ 1 by linarith,show u.2.2 ≤ 1 by linarith⟩⟩

theorem convex_positive (i : Node V E F) : Convex ℝ {u | valid u ∧ 0 < value i u} := by
  rintro u ⟨⟨hu,ku,lu,su⟩,pu⟩ v ⟨⟨hv,kv,lv,sv⟩,pv⟩ a b ha hb h
  refine ⟨⟨add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv),
    add_nonneg (mul_nonneg ha ku) (mul_nonneg hb kv),
    add_nonneg (mul_nonneg ha lu) (mul_nonneg hb lv),?_⟩,?_⟩
  · change a*u.1 + b*v.1 + (a*u.2.1+b*v.2.1) + (a*u.2.2+b*v.2.2) = 1
    linarith [congrArg (a * ·) su,congrArg (b * ·) sv]
  · have pos : 0 < a*value i u + b*value i v := by
      rcases ha.eq_or_lt with e|e
      · have : b = 1 := by linarith
        simpa [← e,this] using pv
      exact add_pos_of_pos_of_nonneg (mul_pos e pu) (mul_nonneg hb pv.le)
    rcases i with a|(b|d) <;> exact pos

def star (c : Chart ends sides W) (i : Node V E F) : Set X :=
  {p | ∃ a : Flag ends sides, a.has i ∧ ∃ u, valid u ∧ 0 < value i u ∧ c.point a u = p}

def openStar (c : Chart ends sides W) (i : Node V E F) : Set W :=
  Subtype.val ⁻¹' c.star i

variable (c : Chart ends sides W)

theorem star_iff (a : Flag ends sides) {u : R3} (hu : valid u) (i : Node V E F) :
    c.point a u ∈ c.star i ↔ a.has i ∧ 0 < value i u := by
  constructor
  · rintro ⟨b,h,v,hv,hp,he⟩
    obtain ⟨rfl,h₁,h₂,h₃⟩ := (c.eq _ _ _ _ hv hu).mp he
    refine ⟨?_,hp⟩
    rcases h with rfl|rfl|rfl
    · exact Or.inl (congrArg Sum.inl (h₁ hp))
    · exact Or.inr (Or.inl (congrArg (fun x => Sum.inr (Sum.inl x)) (h₂ hp)))
    · exact Or.inr (Or.inr (congrArg (fun x => Sum.inr (Sum.inr x)) (h₃ hp)))
  exact fun h => ⟨a,h.1,u,hu,h.2,rfl⟩

theorem peak_eq {a b : Flag ends sides} {i : Node V E F} (ha : a.has i) (hb : b.has i) :
    c.point a (peak i) = c.point b (peak i) := by
  apply (c.eq _ _ _ _ (good_peak i).1 (good_peak i).1).mpr
  rcases ha with rfl|rfl|rfl <;> simpa [Flag.has,peak] using hb

end SurfaceExact.Chart
