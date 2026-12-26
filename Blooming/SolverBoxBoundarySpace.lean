import SolverBoxBoundarySplit
import SolverSweepCuts

namespace Bridge.Workspace.BoxBoundary
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open Emit (ones)
noncomputable section

def cuts (n L M : ℕ) (p c : ℕ → ℤ) : Poly :=
  Pick.cuts n L L M M M (rows n L p) (cube (n+n) M c)

section Algebra
variable {n D L M : ℕ} {p c : ℕ → ℤ}

theorem cuts_degree (n L M : ℕ) (p c : ℕ → ℤ) :
    natDegree (cuts n L M p c) ≤ L+M :=
  Pick.cuts_degree _ _ _ _ _ _ _ _

theorem cuts_ne (a : ∃ j < (L+1)^(n+2), p j ≠ 0) (b : ∃ j < (M+1)^(n+n+3), c j ≠ 0) :
    cuts n L M p c ≠ 0 :=
  Pick.cuts_ne (rows_nonzero a) (cube_nonzero b)

theorem cuts_regular {F : (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → ℝ}
    {P : Set (Fin (n+2) → ℝ)} {Q : Set (Fin (n+n+3) → ℝ)} {I : Set ℝ}
    (hf : Degree D F) (comp : IsCompact {x | F x = 0}) (cont : ContinuousOn h {x | F x = 0})
    (hp : Realizes P {x | F x = 0} h)
    (hq : RealizesFamily Q (pairSet {x | F x = 0} h) (pairedCost n))
    (vp : Vanishes P L p) (vq : Vanishes Q M c)
    (a : ∃ j < (L+1)^(n+2), p j ≠ 0) (b : ∃ j < (M+1)^(n+n+3), c j ≠ 0)
    (op : IsOpen I) (clear : ∀ v ∈ I, (cuts n L M p c).eval v ≠ 0) :
    Regular {x | F x = 0} h I :=
  Pick.cuts_regular (p := rows n L p) (c := cube (n+n) M c) hf comp cont (law hp vp)
    (fun t => (family_law hq vq t).low) (rows_nonzero a) (cube_nonzero b) op clear
end Algebra

variable {X : Type} {s : X → Word} {k n L M : X → ℕ} {p c : X → ℕ → ℤ}

theorem rows_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hc : IntFamily s c) : Walk.Entries s (fun x => rows (k x) (M x) (c x)) := by
  have width := hM.succ.radixPow hk.unarySucc
  intro Y v x u b ctx hu hb
  exact hc x ctx ((hb.mul (width.lift x ctx)).add hu)

theorem cube_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hc : IntFamily s c) : Polar.WeightAccess s (fun x => cube (k x) (M x) (c x)) := by
  have lo := hM.succ.radixPow hk.unarySucc
  have hi := hM.succ.radixPow hk.unarySucc.unarySucc
  intro Y v x u b i ctx hu hb hj
  exact hc x ctx ((hj.mul (hi.lift x ctx)).add ((hb.mul (lo.lift x ctx)).add hu))

theorem cuts_space (hn : Space s (fun x => ones (n x))) (hL : Short s L) (hM : Short s M)
    (hp : IntFamily s p) (hc : IntFamily s c) :
    PolyAccess s (fun x => cuts (n x) (L x) (M x) (p x) (c x)) :=
  Pick.cuts_space (p := fun x => rows (n x) (L x) (p x))
    (c := fun x => cube (n x+n x) (M x) (c x)) hn hL hL hM hM hM
    (rows_space hn hL hp) (cube_space (hn.unaryAdd hn) hM hc)

#print axioms cuts_regular
#print axioms cuts_ne
#print axioms rows_space
#print axioms cube_space
#print axioms cuts_space
end
end Bridge.Workspace.BoxBoundary
