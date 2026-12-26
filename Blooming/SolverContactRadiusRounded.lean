import SolverContactRadiusFinite

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR
open SectionTerms (locus)
open Layout (project project_cont)
open Bridge.Emit (ones)
noncomputable section

def twice (k : ℕ) := k+k
def thrice (k : ℕ) := twice k + k

structure Room (k M h : ℕ) : Prop where
  deg : M+2 ≤ 2^k
  ht : h+2 ≤ 2^k

variable {k M h n d e : ℕ} {q : Table} {P : Term}

theorem Room.middle (ok : Room k M h) :
    evalBits M h (2^k) + 2 ≤ 2^(twice k) := by
  rw [evalBits,twice,pow_add]
  have t := Nat.mul_le_mul_left (2^k) ok.deg
  rw [Nat.mul_add] at t
  have a := ok.ht
  have b := ok.deg
  omega

theorem Room.last (ok : Room k M h) :
    evalBits M (evalBits M h (2^k)) (2^(twice k)) + 2 ≤ 2^(thrice k) := by
  rw [evalBits,thrice,pow_add]
  have t := Nat.mul_le_mul_left (2^(twice k)) ok.deg
  rw [Nat.mul_add] at t
  have a := ok.middle
  have b := ok.deg
  have s : 2^k ≤ 2^(twice k) := Nat.pow_le_pow_right (by decide) (by unfold twice; omega)
  omega

private theorem big {H w t : ℕ} (small : H ≤ 2^w) (le : w+2 ≤ t) : H+1 < 2^t :=
  lt_of_le_of_lt (Nat.succ_le_succ small)
    ((room w).trans_le (Nat.pow_le_pow_right (by decide) le))

theorem Room.cuts (ok : Room k M h)
    (nz : Active M M M q) (height : Height M M M (2^h) q) :
    ∃ i j, Cuts M M M i j (realTable q)
      (size k) (size (thrice k)) ((size (twice k))⁻¹) := by
  have a := height_after (H:=2^h) (h:=h) le_rfl M (2^k)
  have b := height_after a M (2^(twice k))
  have cut := integer_cuts (R:=2^(2^k : ℕ)) (L:=2^(2^(twice k) : ℕ))
    (S:=2^(2^(thrice k) : ℕ)) nz height (big le_rfl ok.ht) (big a ok.middle)
      (big b ok.last)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,size] using cut

theorem size_le {i j : ℕ} (le : i ≤ j) : size i ≤ size j :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.pow_le_pow_right (by decide) le)

theorem Room.test {m : ℕ} (le : m ≤ n) (ok : Room k M h)
    (law : Law (Layout.familySet le P P (radial n) (radial n))
      (Layout.objective n m) M h)
    (base : NoMin n P (size k)) :
    Test le P P (2^k) (2^(thrice k)) (2^(twice k)) := by
  unfold Layout.familySet at law
  rw [radial_eq] at law
  intro x hx y hy
  have H := base.tail hx
  have J := base.tail hy
  have ca := project_cont le
  have hi : size k ≤ size (thrice k) := size_le (by unfold thrice; omega)
  apply projected_contact H J ca ca le_rfl hi
  obtain ⟨q,nz,height,eq⟩ := law
  obtain ⟨i,j,cuts⟩ := ok.cuts nz height
  refine ⟨M,M,M,i,j,realTable q,cuts,?_⟩
  intro R hR S hS
  obtain ⟨p,hp,v,low⟩ := local_cost H J ca ca hR (hi.trans hS)
    (part_open n P x) (part_open n P y) (Layout.fst_cont n m) (Layout.snd_cont n m)
    (Layout.presents le (locus n P) (locus n P) (penalty 0) (penalty 0) R S)
  rw [← v]
  exact eq R S p hp low

structure Rounded {m n : ℕ} (le : m ≤ n) (P : Term) (k : ℕ) : Prop where
  plan : Plan le P (thrice k) (2^k) (2^(thrice k)) (2^(twice k))
  seed : NoMin n P (size k)
  room : ∃ M h, Room k M h ∧ Law (Layout.familySet le P P (radial n) (radial n))
    (Layout.objective n m) M h

theorem rounded_space {X : Type} {s : X → Word} {n m : X → ℕ} {P : X → Term}
    (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (le : ∀ x, m x ≤ n x) :
    ∃ k : X → ℕ, Space s (fun x => ones (k x)) ∧
      ∀ x, Rounded (le x) (P x) (k x) := by
  obtain ⟨M,h,hM,hh,law⟩ := Layout.laws hn hm hp hp (radial_space hn) (radial_space hn) le
  obtain ⟨d,hd,hf⟩ := floor_space hn hp
  obtain ⟨e,he,hg⟩ := safe_space hn.unarySucc (extra_space hn hp)
  obtain ⟨w,hw,ew⟩ := (((hM.add hh).add hd).add he).add (Short.const s 2)
  refine ⟨fun x => (w x).length,hw.unaryLength,fun x => ?_⟩
  let k := (w x).length
  have width : M x + h x + d x + e x + 2 < 2^k :=
    lt_of_eq_of_lt (ew x).symm (Bridge.Controller.value_bound _)
  have ok : Room k (M x) (h x) := ⟨by omega,by omega⟩
  have base : NoMin (n x) (P x) (size k) := by
    apply (hf x).increase
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    change d x + 2 ≤ 2^k
    omega
  have hi : size k ≤ size (thrice k) := size_le (by unfold thrice; omega)
  have sm : (2^(e x) : ℝ) ≤ size k :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show e x ≤ 2^k by omega)
  exact ⟨⟨base.increase hi,safe_mono (hg x) (sm.trans hi),hi,le_rfl,
    ok.test (le x) (law x) base⟩,base,M x,h x,ok,law x⟩

#print axioms rounded_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
