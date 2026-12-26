import RadicalControl

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}


theorem Approx.reciprocal (u : Approx s f) (v : Control s f) :
    Approx s (fun i => (f i)⁻¹) := by
  obtain ⟨k,r,z⟩ := v.separated
  intro n h
  obtain ⟨a,p,t⟩ := u ((h.add r).add (r.add (Tally.const s 2)))
  have g := p.abs.lt (readTiny (r.add (Tally.const s 1)))
  refine ⟨_,Q.ite g (Q.const s 0) p.inv,fun i => ?_⟩
  have l : |a i| < tiny (k i+1) ↔ |(a i:ℝ)| < step (k i+1) := by
    rw [←tiny_eq]
    exact_mod_cast Iff.rfl
  simp only [apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_zero,Rat.cast_inv,l]
  exact invert_error (n:=n i) (k:=k i) (z i) (t i)

structure Tame (s : X → Word) (f : X → ℝ) : Prop where
  run : ∀ {Y : Type} {u : Y → Word} (v : Y → X), Computes u (fun y => s (v y)) →
    Control u (fun y => f (v y)) ∧ Approx u (fun y => f (v y))

namespace Tame
variable {Y : Type} {u : Y → Word}

theorem self (a : Tame s f) : Control s f ∧ Approx s f :=
  a.run id (Computes.source s)

theorem lift (a : Tame s f) (v : Y → X) (b : Computes u (fun y => s (v y))) :
    Tame u (fun y => f (v y)) :=
  ⟨fun w h => a.run (v ∘ w) (b.lift w h)⟩

theorem change (a : Tame s f) (e : ∀ x, f x = g x) : Tame s g :=
  (funext e) ▸ a

theorem rational {q : X → ℚ} (h : Q s q) : Tame s (fun i => (q i:ℝ)) := by
  constructor
  intro Y u v b
  have t : Q u (fun y => q (v y)) := Computes.lift h v b
  exact ⟨Control.basic t,Approx.exactQ t⟩

theorem fixed (s : X → Word) {c : ℝ} {k : ℕ} (h : Height k c) :
    Tame s (fun _ => c) := by
  obtain ⟨p,q,hq,_,_,eq⟩ := h
  apply (rational (Q.const s ((p:ℚ)/q))).change
  intro _
  push_cast
  exact (div_eq_iff (by exact_mod_cast hq : (q:ℝ) ≠ 0)).mpr (eq.symm.trans (mul_comm _ _))

theorem zero (s : X → Word) : Tame s (fun _ => 0) := fixed s Height.zero
theorem one (s : X → Word) : Tame s (fun _ => 1) := fixed s Height.one
theorem numeral (s : X → Word) (n : ℕ) [n.AtLeastTwo] :
    Tame s (fun _ => OfNat.ofNat n) := fixed s (Height.numeral n)

theorem tally {n : X → ℕ} (h : Tally s n) : Tame s (fun i => (n i:ℝ)) :=
  (rational h.asRat).change fun i => by simp

theorem add (a : Tame s f) (b : Tame s g) :
    Tame s (fun x => f x + g x) := by
  constructor
  intro Y u v p
  exact ⟨(a.run v p).1.add (b.run v p).1,Approx.add (a.run v p).2 (b.run v p).2⟩

theorem neg (a : Tame s f) : Tame s (fun x => -f x) := by
  constructor
  intro Y u v p
  exact ⟨(a.run v p).1.neg,Approx.neg (a.run v p).2⟩

theorem sub (a : Tame s f) (b : Tame s g) : Tame s (fun x => f x - g x) :=
  (a.add b.neg).change fun _ => (sub_eq_add_neg _ _).symm

theorem mul (a : Tame s f) (b : Tame s g) :
    Tame s (fun x => f x * g x) := by
  constructor
  intro Y u v p
  obtain ⟨j,k⟩ := a.run v p
  obtain ⟨m,n⟩ := b.run v p
  exact ⟨j.mul m,k.mul n j.bound m.bound⟩

theorem inv (a : Tame s f) : Tame s (fun x => (f x)⁻¹) := by
  constructor
  intro Y u v p
  exact ⟨(a.run v p).1.inv,Approx.reciprocal (a.run v p).2 (a.run v p).1⟩

theorem div (a : Tame s f) (b : Tame s g) : Tame s (fun x => f x / g x) :=
  (a.mul b.inv).change fun _ => (div_eq_mul_inv _ _).symm

theorem sqrt (a : Tame s f) : Tame s (fun x => Real.sqrt (f x)) :=
  ⟨fun v p => ⟨(a.run v p).1.sqrt,Approx.sqrt (a.run v p).2⟩⟩

theorem pow (a : Tame s f) (n : ℕ) : Tame s (fun x => f x ^ n) := by
  induction n with
  | zero => exact (one s).change fun _ => (pow_zero _).symm
  | succ n ih => exact (a.mul ih).change fun _ => (mul_comm _ _).trans (pow_succ _ n).symm

theorem of_parts {P : X → Prop} {t : X → Word} (test : Computes s t)
    (e : ∀ i, (t i).headD false = true ↔ P i)
    (l : Tame (fun z : Subtype P => s z.val) (fun z => f z.val))
    (r : Tame (fun z : {i // ¬P i} => s z.val) (fun z => f z.val)) : Tame s f := by
  constructor
  intro Y u v j
  constructor
  · intro Z w p a b F
    let m := fun z : Z => ∃ d : p z, P (v (a ⟨z,d⟩))
    let L := fun z => p z ∧ m z
    let R := fun z => p z ∧ ¬ m z
    let iL : Subtype L → Subtype p := fun z => ⟨z.val,z.property.1⟩
    let iR : Subtype R → Subtype p := fun z => ⟨z.val,z.property.1⟩
    have qL : ∀ z, P (v (a (iL z))) := fun z => by
      obtain ⟨d,k⟩ := z.property.2
      exact k
    have qR : ∀ z, ¬P (v (a (iR z))) := fun z u => z.property.2 ⟨z.property.1,u⟩
    obtain ⟨G,g,g₁,d,c,k⟩ := l.self.1 Z w L (fun z => ⟨_,qL z⟩)
      ((j.lift a b).lift iL (Computes.source _)) F
    obtain ⟨H,h,h₁,D,C,K⟩ := r.self.1 Z w R (fun z => ⟨_,qR z⟩)
      ((j.lift a b).lift iR (Computes.source _)) G
    refine ⟨H,fun x u => h x (g x u),fun i y q => h₁ i y (g₁ i y q),_,H.core.cut m (h _ c) C,fun z => ?_⟩
    dsimp only
    split
    · rename_i M
      exact k ⟨z.val,z.property,M⟩
    · rename_i M
      exact K ⟨z.val,z.property,M⟩
  intro n z
  let L := fun y => P (v y)
  let R := fun y => ¬P (v y)
  have left := l.run (u:=fun i : Subtype L => u i.val)
    (fun i => ⟨v i.val,i.property⟩) (j.lift Subtype.val (Computes.source _))
  have right := r.run (u:=fun i : Subtype R => u i.val)
    (fun i => ⟨v i.val,i.property⟩) (j.lift Subtype.val (Computes.source _))
  obtain ⟨x,⟨A,a,d⟩,k⟩ := left.2 (n:=fun i => n i.val) (z.lift Subtype.val (Computes.source _))
  obtain ⟨y,⟨B,b,D⟩,K⟩ := right.2 (n:=fun i => n i.val) (z.lift Subtype.val (Computes.source _))
  classical
  refine ⟨fun i => if h : P (v i) then x ⟨i,h⟩ else y ⟨i,h⟩,?_,fun i => ?_⟩
  · apply ((test.lift v j).choose ((Computes.source u).map a) ((Computes.source u).map b)).change
    intro i
    dsimp only
    by_cases p : P (v i)
    · rw [ite_eq_left ((e _).mpr p),dite_eq_left p]
      exact d ⟨i,p⟩
    · rw [ite_eq_right (mt (e _).mp p),dite_eq_right p]
      exact D ⟨i,p⟩
  dsimp only
  split
  · rename_i p
    exact k ⟨i,p⟩
  · rename_i p
    exact K ⟨i,p⟩

theorem choose {p : X → Word} (h : Computes s p) (a : Tame s f) (b : Tame s g) :
    Tame s (fun x => if (p x).headD false then f x else g x) := by
  apply of_parts (P:=fun i => (p i).headD false = true) h (fun _ => Iff.rfl)
  · exact (a.lift Subtype.val (Computes.source _)).change (fun x => (ite_eq_left x.property).symm)
  exact (b.lift Subtype.val (Computes.source _)).change (fun x => (ite_eq_right x.property).symm)

end Tame
#print axioms Tame.choose
#print axioms Tame.sqrt
end PairedInteger.Radical
end
