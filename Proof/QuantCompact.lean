import QuantStartTime

namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane TriangleTree.Deform Grid FreeNet.BitGrid

theorem free_bound {K : ℕ} {x : V} (hx : Bound K x) : Bound (10*K+16) (free x) := by
  let n : V := (1,0,0)
  have e : Bound 0 n := by
    simp only [n,Bound,Rat.cast_one,Rat.cast_zero]
    exact ⟨Height.one,Height.zero,Height.zero⟩
  have a := e.signed x
  have k := a.sub hx
  have ratio : Height (9*K+14) ((2 * dot (seed n x) (seed n x - x) /
      dot (seed n x - x) (seed n x - x) : ℚ) : ℝ) := by
    push_cast
    exact ((Height.two.mul (a.inner k)).div (k.inner k)).mono (by omega)
  exact (a.sub (k.smul ratio)).mono (by omega)

variable {α : Type} {e B p H : ℕ} {f : α → R} {g : α → V} {a b c d : α}

theorem compact_size (r : Robust e B p f g) (H : ℕ) (a b c d : α) :
    (fixedStart g B p H a b c d).Small (rootBits (stableAllowance B p H) (B+2)) := by
  let K := initialBits (stableAllowance B p H) B p
  let L := width (stableAllowance B p H) (B+2)
  have lim : (B+1+p) + (10*K+16) ≤ 2*L := by
    unfold L width level K initialBits requestBits marginBits stableAllowance allowance stableBits budget
    omega
  have h (i) : Bound (B+1+p) (g i) := r.height i
  have unit (u v x : V) : Bound (10*K+16) (free (axis u v x K)) :=
    free_bound (quantize_small _ _)
  have base (u v x : V) (i : α) : planeBound (6*L+2) (firstPlane u v x (g i) K) :=
    ⟨(unit u v x).mono (by omega),((h i).inner (unit u v x)).mono (by omega)⟩
  have meetB (i j l x : α) :
      Bound (rootBits (stableAllowance B p H) (B+2)) (firstMeet (g i) (g j) (g l) (g x) K).point :=
    meet_height (base (g i) (g j) (g x) x) (base (g i) (g l) (g x) i)
      (base (g j) (g l) (g x) j)
  have m : 2*L ≤ rootBits (stableAllowance B p H) (B+2) := by unfold L rootBits; omega
  have l : 10*K+16 ≤ rootBits (stableAllowance B p H) (B+2) := by omega
  exact ⟨(h a).mono (by omega),meetB _ _ _ _,meetB _ _ _ _,(h d).mono (by omega),
    (unit _ _ _).mono l,(unit _ _ _).mono l,(unit _ _ _).mono l,(unit _ _ _).mono l⟩

theorem stable_compact (q : Robust e B p f g) (hd : Four.distinct (a,b,c,d)) (H : ℕ) :
    let s := fixedStart g B p H a b c d
    s.Valid ∧ s.Small (rootBits (stableAllowance B p H) (B+2)) ∧
      (Quad.lifted s).within (step (stableBits B p)) (Tagged.quad (lift ∘ g) a b c d) ∧
      ∀ t : Tagged α, t.proper → t.free a → t.free b → t.free c → t.free d →
        depth (t.read f) ≤ H →
        Realizes s (step (stableBits B p)) (stableAllowance B p H) (t.read (lift ∘ g))
          (instructions g (stableAllowance B p H) t a b c d) := by
  obtain ⟨v,_,h,r⟩ := fixed_stable q hd H
  exact ⟨v,compact_size q H a b c d,h,r⟩

#print axioms stable_compact
end SaddleMount.TrianglePair.Approx.Quant
