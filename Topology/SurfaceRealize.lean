import SurfaceFan

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500

variable {V E F : Type} {ends : E → Finset V} {sides : E → Finset F}

def trace (v : V → R3) (m : E → R3) (a : Flag ends sides) (s : ℝ) :=
  mix (v a.x) (m a.e) s

structure Realization (ends : E → Finset V) (sides : E → Finset F) where
  face : F → Set R3
  vertex : V → R3
  middle : E → R3
  center : F → R3
  convex : ∀ f, Convex ℝ (face f)
  compact : ∀ f, IsCompact (face f)
  within : ∀ f, center f ∈ face f
  flags : ∀ f, ∃ a : Flag ends sides, a.f = f
  boundary : ∀ (a : Flag ends sides) t, t ∈ Icc (0:ℝ) 1 →
    Terminal (face a.f) (center a.f) (trace vertex middle a t)
  other : ∀ f g, f ≠ g → ∀ p ∈ face f, p ∈ face g → Terminal (face f) (center f) p
  all : ∀ f p, Terminal (face f) (center f) p →
    ∃ a : Flag ends sides, a.f = f ∧ ∃ t ∈ Icc (0:ℝ) 1, trace vertex middle a t = p
  sides_eq : ∀ (a b : Flag ends sides) s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    (trace vertex middle a s = trace vertex middle b t ↔
      s = t ∧ (s < 1 → a.x = b.x) ∧ (0 < s → a.e = b.e))

namespace Realization
variable (G : Realization ends sides)

def atFlag (a : Flag ends sides) (u : R3) :=
  u.1 • G.vertex a.x + u.2.1 • G.middle a.e + u.2.2 • G.center a.f

def radial (a : Flag ends sides) (r s : ℝ) :=
  mix (G.center a.f) (trace G.vertex G.middle a s) r

def weights (r s : ℝ) : R3 := (r*(1-s),r*s,1-r)

theorem rew (a : Flag ends sides) (r s : ℝ) :
    G.atFlag a (weights r s) = G.radial a r s := by
  ext <;> simp [weights,atFlag,radial,trace,mix] <;> ring

theorem weights_ok {r s : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    valid (weights r s) :=
  ⟨mul_nonneg hr.1 (sub_nonneg.mpr hs.2),mul_nonneg hr.1 hs.1,
    sub_nonneg.mpr hr.2, by simp only [weights]; ring⟩

theorem coordinates {u : R3} (h : valid u) :
    ∃ r ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, weights r s = u := by
  rcases u with ⟨x,y,z⟩
  change 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 at h
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨x+y,⟨by linarith,by linarith⟩,?_⟩
  rcases eq_or_lt_of_le (add_nonneg a b) with h|h
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    ext <;> simp only [weights] <;> linarith
  refine ⟨y/(x+y),⟨div_nonneg b h.le,(div_le_one h).mpr (by linarith)⟩,?_⟩
  ext <;> simp only [weights]
  · rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne']; ring
  · exact mul_div_cancel₀ _ h.ne'
  linarith

theorem belongs (a : Flag ends sides) {r s : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : G.radial a r s ∈ G.face a.f :=
  G.convex _ (G.within _) (G.boundary _ _ hs).1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

theorem onto (p : R3) :
    p ∈ ⋃ f, G.face f ↔ ∃ a u, valid u ∧ G.atFlag a u = p := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨f,h⟩
    by_cases e : p = G.center f
    · obtain ⟨a,eq⟩ := G.flags f
      exact ⟨a,(0,0,1),by norm_num [valid],by simp [atFlag,eq,e]⟩
    obtain ⟨q,hq,t,ht,rfl⟩ := terminal_exists (G.compact f) h e
    obtain ⟨a,rfl,s,hs,rfl⟩ := G.all f q hq
    exact ⟨a,weights t s,weights_ok ht hs,G.rew _ _ _⟩
  · rintro ⟨a,u,hu,rfl⟩
    obtain ⟨r,hr,s,hs,rfl⟩ := coordinates hu
    rw [rew]
    exact ⟨a.f,G.belongs a hr hs⟩

theorem compare {a b : Flag ends sides} {r s t u : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (e : G.radial a r s = G.radial b t u) :
    r = t ∧ (0 < r → s = u ∧ (s < 1 → a.x = b.x) ∧ (0 < s → a.e = b.e)) ∧
      (r < 1 → a.f = b.f) := by
  by_cases ab : a.f = b.f
  · unfold radial at e
    rw [ab] at e
    have left := G.boundary a _ hs
    rw [ab] at left
    have right := G.boundary b _ hu
    have eq := le_antisymm (terminal_order left right.1 hr.1 ht.1 e)
      (terminal_order right left.1 ht.1 hr.1 e.symm)
    subst t
    exact ⟨rfl,fun k => (G.sides_eq _ _ _ _ hs hu).mp (ray_inj k e),fun _ => ab⟩
  have h := G.belongs a hr hs
  have k := G.belongs b ht hu
  have er := (G.other _ _ ab _ h (e.symm ▸ k)).2 _ (G.boundary _ _ hs).1 _ hr rfl
  have et := (G.other _ _ (Ne.symm ab) _ k (e ▸ h)).2 _ (G.boundary _ _ hu).1 _ ht rfl
  subst r t
  simp only [radial,mix_one] at e
  exact ⟨rfl,fun _ => (G.sides_eq _ _ _ _ hs hu).mp e,fun h => (lt_irrefl _ h).elim⟩

end Realization
end SurfaceExact
