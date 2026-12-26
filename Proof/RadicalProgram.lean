import RadicalInverse
import RadicalRoot

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


structure Readable (s : X → Word) (f : X → ℝ) : Prop where
  run : ∀ {Y : Type} {u : Y → Word} (v : Y → X), Computes u (fun y => s (v y)) →
    Tower u (fun y => f (v y)) ∧ Approx u (fun y => f (v y))

namespace Readable
variable {Y : Type} {u : Y → Word}

theorem self (a : Readable s f) : Tower s f ∧ Approx s f :=
  a.run id (Computes.source s)

theorem lift (a : Readable s f) (v : Y → X) (b : Computes u (fun y => s (v y))) :
    Readable u (fun y => f (v y)) :=
  ⟨fun w h => a.run (v ∘ w) (b.lift w h)⟩

theorem change (a : Readable s f) (e : ∀ x, f x = g x) : Readable s g :=
  (funext e) ▸ a

theorem rational {q : X → ℚ} (h : Q s q) : Readable s (fun i => (q i:ℝ)) := by
  constructor
  intro Y u v b
  have t : Q u (fun y => q (v y)) := Computes.lift h v b
  exact ⟨Tower.computed t,Approx.exactQ t⟩

theorem fixed (s : X → Word) {c : ℝ} {k : ℕ} (h : Height k c) :
    Readable s (fun _ => c) := by
  obtain ⟨p,q,hq,_,_,eq⟩ := h
  apply (rational (Q.const s ((p:ℚ)/q))).change
  intro _
  push_cast
  exact (div_eq_iff (by exact_mod_cast hq : (q:ℝ) ≠ 0)).mpr (eq.symm.trans (mul_comm _ _))

theorem zero (s : X → Word) : Readable s (fun _ => 0) := fixed s Height.zero
theorem one (s : X → Word) : Readable s (fun _ => 1) := fixed s Height.one
theorem numeral (s : X → Word) (n : ℕ) [n.AtLeastTwo] :
    Readable s (fun _ => OfNat.ofNat n) := fixed s (Height.numeral n)

theorem tally {n : X → ℕ} (h : Tally s n) : Readable s (fun i => (n i:ℝ)) :=
  (rational h.asRat).change fun i => by simp

theorem add (a : Readable s f) (b : Readable s g) :
    Readable s (fun x => f x + g x) := by
  constructor
  intro Y u v p
  exact ⟨(a.run v p).1.add (b.run v p).1,Approx.add (a.run v p).2 (b.run v p).2⟩

theorem neg (a : Readable s f) : Readable s (fun x => -f x) := by
  constructor
  intro Y u v p
  exact ⟨by simpa only [zero_sub] using (Tower.zero u).sub (a.run v p).1,Approx.neg (a.run v p).2⟩

theorem sub (a : Readable s f) (b : Readable s g) : Readable s (fun x => f x - g x) :=
  (a.add b.neg).change fun _ => (sub_eq_add_neg _ _).symm

theorem mul (a : Readable s f) (b : Readable s g) :
    Readable s (fun x => f x * g x) := by
  constructor
  intro Y u v p
  obtain ⟨j,k⟩ := a.run v p
  obtain ⟨m,n⟩ := b.run v p
  exact ⟨j.mul m,k.mul n j.bound m.bound⟩

theorem inv (a : Readable s f) : Readable s (fun x => (f x)⁻¹) := by
  constructor
  intro Y u v p
  exact ⟨(a.run v p).1.inv,Approx.inv (a.run v p).2 (a.run v p).1⟩

theorem div (a : Readable s f) (b : Readable s g) : Readable s (fun x => f x / g x) :=
  (a.mul b.inv).change fun _ => (div_eq_mul_inv _ _).symm

theorem sqrt (a : Readable s f) : Readable s (fun x => Real.sqrt (f x)) :=
  ⟨fun v p => ⟨(a.run v p).1.sqrt,Approx.sqrt (a.run v p).2⟩⟩

theorem pow (a : Readable s f) (n : ℕ) : Readable s (fun x => f x ^ n) := by
  induction n with
  | zero => exact (one s).change fun _ => (pow_zero _).symm
  | succ n ih => exact (a.mul ih).change fun _ => (mul_comm _ _).trans (pow_succ _ n).symm

theorem choose {p : X → Word} (h : Computes s p) (a : Readable s f) (b : Readable s g) :
    Readable s (fun x => if (p x).headD false then f x else g x) := by
  constructor
  intro Y u v j
  obtain ⟨l,m⟩ := a.run v j
  obtain ⟨r,t⟩ := b.run v j
  refine ⟨?_,?_⟩
  · convert l.cut r (fun i => (p (v i)).headD false = true) using 1
    funext i
    split <;> rename_i H <;> simp [H]
  intro n z
  obtain ⟨aa,k,w⟩ := m z
  obtain ⟨bb,o,e⟩ := t z
  refine ⟨fun i => if (p (v i)).headD false then aa i else bb i,?_,fun i => ?_⟩
  · apply ((h.lift v j).choose k o).change
    intro i
    dsimp only
    split <;> rfl
  · dsimp only
    split
    · exact w i
    · exact e i

end Readable
#print axioms Readable.choose
#print axioms Readable.sqrt
end PairedInteger.Radical
end
