import QuantInstructions
import GridStability

namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane TriangleTree.Deform Grid

variable {α : Type} {e B p H : ℕ} {f : α → R} {g : α → V} {a b c d : α}
  {t : Tagged α} {s : Boundary}

def stableAllowance (B p H : ℕ) := allowance (stableBits B p) B p H

theorem stable_limit_step (B p : ℕ) : step (stableBits B p+2) < step (stableBits B p) := by
  linarith only [step_pos (stableBits B p+2),half_step (stableBits B p+1),
    half_step (stableBits B p)]

theorem stable_start (start : Acc (stableAllowance B p H) s (Tagged.quad (lift ∘ g) a b c d)) :
    s.Valid ∧ (Quad.lifted s).within (step (stableBits B p)) (Tagged.quad (lift ∘ g) a b c d) := by
  have u := start.lower (show stableBits B p+2 ≤ stableAllowance B p H by
    unfold stableAllowance allowance budget; omega)
  have h := stable_limit_step B p
  exact ⟨u.2.2.2.2,point_close u.1 h,point_close u.2.1 h,point_close u.2.2.1 h,
    point_close u.2.2.2.1 h⟩

theorem realize_stable (q : Robust e B p f g) (hd : Four.distinct (a,b,c,d))
    (ht : t.proper) (ha : t.free a) (hb : t.free b) (hc : t.free c) (he : t.free d)
    (dep : depth (t.read f) ≤ H)
    (start : Acc (stableAllowance B p H) s (Tagged.quad (lift ∘ g) a b c d)) :
    Realizes s (step (stableBits B p)) (stableAllowance B p H) (t.read (lift ∘ g))
      (instructions g (stableAllowance B p H) t a b c d) :=
  realize_instructions q hd ht ha hb hc he dep start le_rfl (stable_limit_step B p)

theorem stable_boundaries (q : Robust e B p f g) (hd : Four.distinct (a,b,c,d)) (H : ℕ) :
    ∃ s : Boundary, s.Valid ∧ s.Small (rootBits (stableAllowance B p H) (B+2)) ∧
      (Quad.lifted s).within (step (stableBits B p)) (Tagged.quad (lift ∘ g) a b c d) ∧
      ∀ t : Tagged α, t.proper → t.free a → t.free b → t.free c → t.free d →
        depth (t.read f) ≤ H →
        Realizes s (step (stableBits B p)) (stableAllowance B p H) (t.read (lift ∘ g))
          (instructions g (stableAllowance B p H) t a b c d) := by
  have u (i) : len (lift (g i)) ≤ (2:ℝ)^(2*(B+2)) := length_bound (q.size i)
  have v : Enclosed (B+2) (Tagged.quad (lift ∘ g) a b c d) := ⟨u a,u b,u c,u d⟩
  obtain ⟨w,hw,acc⟩ := initial (stableAllowance B p H) v
  have good := stable_start acc
  exact ⟨w,good.1,hw,good.2,fun _ ht ha hb hc he dep => realize_stable q hd ht ha hb hc he dep acc⟩

#print axioms realize_stable
#print axioms stable_boundaries
end SaddleMount.TrianglePair.Approx.Quant
