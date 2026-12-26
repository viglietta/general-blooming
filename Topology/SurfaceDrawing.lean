import SurfaceAdapter
import SurfaceReverse

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {ends : E → Finset V} {sides : E → Finset F}


def Exclusive (K : F → Set R3) (f : F) (p : R3) := ∀ g, p ∈ K g → g = f

structure Drawing (ends : E → Finset V) (sides : E → Finset F) where
  atlas : AtlasCore ends sides
  vertex : V → R3
  face : F → Set R3
  injective : Function.Injective vertex
  corners : ∀ e x f, x ∈ ends e → f ∈ sides e → vertex x ∈ face f
  compact : ∀ f, IsCompact (face f)
  convex : ∀ f, Convex ℝ (face f)
  extreme : ∀ f x, vertex x ∈ face f → ∀ y ∈ face f, ∀ z ∈ face f,
    ∀ s ∈ Ioo (0:ℝ) 1, mix y z s = vertex x → y = vertex x ∧ z = vertex x
  apart : ∀ f g, f ≠ g → ¬face f ⊆ face g
  meet : ∀ f g, f ≠ g → ∀ y ∈ face f, ∀ z ∈ face f, ∀ t ∈ Ioo (0:ℝ) 1,
    mix y z t ∈ face g → y ∈ face g ∧ z ∈ face g
  extend : ∀ f p, p ∈ face f → Exclusive face f p → ∀ q ∈ face f,
    ∃ y ∈ face f, ∃ t ∈ Ioo (0:ℝ) 1, mix q y t = p
  touched : ∀ f g, f ≠ g → ∀ p ∈ face f, p ∈ face g →
    ∃ e, f ∈ sides e ∧ ∃ a b, a ≠ b ∧ ends e = {a,b} ∧
      ∃ t ∈ Icc (0:ℝ) 1, mix (vertex a) (vertex b) t = p
  identifies : ∀ e a b, a ≠ b → ends e = {a,b} →
    ∀ f, vertex a ∈ face f → vertex b ∈ face f → f ∈ sides e
  unique : Function.Injective sides

namespace Drawing
variable (D : Drawing ends sides)

include D in
theorem exists_flag (f : F) : ∃ a : Flag ends sides, a.f = f := by
  obtain ⟨x,e,h,k⟩ := D.atlas.everyF f
  exact ⟨⟨x,e,f,h,k⟩,rfl⟩

theorem center_exists (f : F) : ∃ p ∈ D.face f, Exclusive D.face f p := by
  have good (I : Finset F) : ∃ p ∈ D.face f, ∀ g ∈ I, p ∈ D.face g → g = f := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨a,rfl⟩ := D.exists_flag f
      exact ⟨_,D.corners _ _ _ a.hx a.hf,by simp⟩
    | @insert g I _ ih =>
      obtain ⟨p,hp,ok⟩ := ih
      by_cases e : f = g
      · subst g
        refine ⟨_,hp,?_⟩
        intro h hh ph
        rcases Finset.mem_insert.mp hh with rfl|k
        · rfl
        exact ok _ k ph
      obtain ⟨q,hq,bad⟩ := Set.not_subset.mp (D.apart f g e)
      have h : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
      refine ⟨mix p q (1/2), D.convex _ hp hq (by norm_num) (by norm_num) (by norm_num),?_⟩
      intro j hj pj
      by_contra n
      obtain ⟨p',q'⟩ := D.meet f j (Ne.symm n) p hp q hq _ h pj
      rcases Finset.mem_insert.mp hj with rfl|k
      · exact bad q'
      exact n (ok _ k p')
  obtain ⟨p,h,e⟩ := good Finset.univ
  exact ⟨p,h,fun g => e g (Finset.mem_univ g)⟩

def center (f : F) := (D.center_exists f).choose

theorem within (f : F) : D.center f ∈ D.face f := (D.center_exists f).choose_spec.1

theorem terminal {f : F} {p : R3} (hp : p ∈ D.face f) :
    Terminal (D.face f) (D.center f) p ↔ ¬Exclusive D.face f p := by
  constructor
  · intro e h
    obtain ⟨y,hy,t,ht,k⟩ := D.extend f p hp h _ (D.within f)
    exact ht.2.ne (e.2 _ hy _ ⟨ht.1.le,ht.2.le⟩ k)
  intro fail
  refine ⟨hp,?_⟩
  intro y hy t ht eq
  by_contra n
  apply fail
  intro g hg
  have ex := (D.center_exists f).choose_spec.2
  by_contra h
  have he : D.center f ∈ D.face g := by
    rcases ht.1.eq_or_lt with zero|pos
    · rw [← zero,mix_zero] at eq
      exact eq.symm ▸ hg
    exact (D.meet f g (Ne.symm h) _ (D.within f) _ hy t ⟨pos,lt_of_le_of_ne ht.2 n⟩
      (eq.symm ▸ hg)).1
  exact h (ex g he)

end Drawing
end SurfaceExact
