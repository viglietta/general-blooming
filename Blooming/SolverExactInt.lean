import SolverSignSpace
import SolverGrowth
import SolverWideMod
import SolverSigned
import SolverResidueFamily

namespace Bridge.Workspace
open Complexity

structure ExactInt {X : Type} (s : X → Word) (z : X → ℤ) : Prop where
  query : Residues s z
  width : ∃ w, Short s w ∧ ∀ x, (z x).natAbs < 2^(w x)

variable {X Y : Type} {s : X → Word} {t : Y → Word} {a b : X → ℤ} {n i : X → ℕ}

theorem Wide.exactInt (h : Wide s n) : ExactInt s (fun x => (n x : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro Y u x m hx hm pos
    exact (h.lift x hx).rem hm pos
  · simpa only [Int.natAbs_natCast] using h.2

theorem Short.exactInt (h : Short s n) : ExactInt s (fun x => (n x : ℤ)) := h.wide.exactInt

theorem Short.chooseInt (hn : Short s n) (hi : Short s i) :
    ExactInt s (fun x => ((n x).choose (i x) : ℤ)) :=
  ⟨hn.chooseResidues hi,_,hn.succ,fun _ => choose_growth _ _⟩

namespace ExactInt

theorem const (s : X → Word) (z : ℤ) : ExactInt s (fun _ => z) :=
  ⟨Residues.const s z,_,Short.const s z.natAbs,fun _ => Nat.lt_two_pow_self⟩

theorem change (h : ExactInt s a) (e : ∀ x, a x = b x) : ExactInt s b := (funext e) ▸ h

theorem lift (ha : ExactInt s a) (x : Y → X) (hx : Space t (fun y => s (x y))) :
    ExactInt t (fun y => a (x y)) := by
  obtain ⟨_,hw,bd⟩ := ha.width
  exact ⟨Residues.lift ha.query x hx,_,hw.lift x hx,fun y => bd (x y)⟩

theorem neg (ha : ExactInt s a) : ExactInt s (fun x => -a x) := by
  refine ⟨Residues.neg ha.query, ?_⟩
  simpa only [Int.natAbs_neg] using ha.width

theorem add (ha : ExactInt s a) (hb : ExactInt s b) :
    ExactInt s (fun x => a x + b x) := by
  obtain ⟨u,hu,la⟩ := ha.width
  obtain ⟨v,hv,lb⟩ := hb.width
  refine ⟨Residues.add ha.query hb.query,_,(hu.add hv).succ,fun x => ?_⟩
  have l := (la x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (v x)))
  have r := (lb x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (u x)))
  rw [pow_succ]
  have := Int.natAbs_add_le (a x) (b x)
  omega

theorem sub (ha : ExactInt s a) (hb : ExactInt s b) :
    ExactInt s (fun x => a x - b x) :=
  (ha.add hb.neg).change fun _ => (sub_eq_add_neg _ _).symm

theorem mul (ha : ExactInt s a) (hb : ExactInt s b) :
    ExactInt s (fun x => a x * b x) := by
  obtain ⟨_,hu,la⟩ := ha.width
  obtain ⟨_,hv,lb⟩ := hb.width
  refine ⟨Residues.mul ha.query hb.query,_,hu.add hv,fun x => ?_⟩
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (la x) (lb x)

theorem pow (ha : ExactInt s a) (hn : Short s n) :
    ExactInt s (fun x => a x ^ n x) := by
  obtain ⟨_,hw,bd⟩ := ha.width
  exact ⟨Residues.pow ha.query hn,_,(hn.mul hw).succ,fun x => power_growth _ _ _ (bd x)⟩

theorem sign (ha : ExactInt s a) : Space s (fun x => [decide (a x < 0)]) := by
  obtain ⟨_,hw,bd⟩ := ha.width
  exact Residues.sign ha.query hw bd

theorem lt_bit (ha : ExactInt s a) (hb : ExactInt s b) :
    Space s (fun x => [decide (a x < b x)]) :=
  (ha.sub hb).sign.change fun _ => by simp

theorem eq_bit (ha : ExactInt s a) (hb : ExactInt s b) :
    Space s (fun x => [decide (a x = b x)]) := by
  have d := ha.sub hb
  apply ((d.mul d).lt_bit (const s 1)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,← sq]
  have := sq_nonneg (a x - b x)
  have h := sq_eq_zero_iff (a:=a x - b x)
  omega

end ExactInt

theorem Signed.exactInt (h : Signed s a) : ExactInt s a := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  exact (ha.exactInt.sub hb.exactInt).change fun x => (e x).symm

#print axioms Short.chooseInt
#print axioms ExactInt.mul
#print axioms ExactInt.pow
#print axioms ExactInt.lt_bit
#print axioms ExactInt.eq_bit
#print axioms Signed.exactInt
end Bridge.Workspace
