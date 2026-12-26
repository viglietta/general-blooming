import EffectivePlaneRealization

namespace SaddleMount.EffectivePlane
open ExplicitNormal FreeNet.BitGrid

structure Link where
  first : Plane
  second : Plane
  thick : ℚ
  target : V

def Link.bounded (k : ℕ) (s : Link) : Prop :=
  planeBound k s.first ∧ planeBound k s.second ∧ Height k s.thick ∧ Bound k s.target

def Link.apply (s : Link) (c : Plane) :=
  pass s.first s.second c s.thick s.target

def chain : List Link → Plane → Plane
  | [], c => c
  | s::ss, c => chain ss (s.apply c)

theorem chain_height (ss : List Link) {k : ℕ} {c : Plane}
    (h : ∀ s ∈ ss, Link.bounded k s) (hc : planeBound k c) :
    planeBound ((2^ss.length)^18 * (k+1) - 1) (chain ss c) := by
  induction ss generalizing k c with
  | nil => simpa [chain]
  | cons s ss ih =>
    have hs := h s (List.mem_cons_self ..)
    have next : planeBound (121140*k+82178) (s.apply c) :=
      pass_height hs.1 hs.2.1 hc hs.2.2.1 hs.2.2.2
    have rest (t) (ht : t ∈ ss) : Link.bounded (121140*k+82178) t := by
      obtain ⟨hx,hy,hz,hw⟩ := h t (List.mem_cons_of_mem s ht)
      exact ⟨hx.mono (by omega),hy.mono (by omega),hz.mono (by omega),hw.mono (by omega)⟩
    apply (ih rest next).mono
    apply Nat.sub_le_sub_right
    rw [List.length_cons,pow_succ (2:ℕ) ss.length,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (by norm_num; omega)

theorem chain_polynomial {ss : List Link} {k N : ℕ} {c : Plane}
    (depth : 2^ss.length ≤ N) (h : ∀ s ∈ ss, Link.bounded k s) (hc : planeBound k c) :
    planeBound (N^18 * (k+1)) (chain ss c) := by
  apply (chain_height ss h hc).mono
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left depth _))

theorem chain_four {ss : List Link} {k : ℕ} {c : Plane}
    (depth : ss.length ≤ 4) (h : ∀ s ∈ ss, Link.bounded k s) (hc : planeBound k c) :
    planeBound (2^72 * (k+1)) (chain ss c) := by
  have up : 2^ss.length ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) depth
  rw [show (2:ℕ)^72 = (2^4)^18 by rw [← pow_mul]]
  exact chain_polynomial up h hc

#print axioms chain_polynomial
#print axioms chain_four
end SaddleMount.EffectivePlane
