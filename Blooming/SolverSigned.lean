import SolverWide

namespace Bridge.Workspace
open Complexity

def Signed {X : Type} (s : X → Word) (z : X → ℤ) : Prop :=
  ∃ a b : X → ℕ, Wide s a ∧ Wide s b ∧ ∀ x, z x = (a x : ℤ) - b x

variable {X Y : Type} {s : X → Word} {t : Y → Word} {a : X → ℕ} {f g : X → ℤ}

theorem Wide.signed (h : Wide s a) : Signed s (fun x => (a x : ℤ)) :=
  ⟨a,fun _ => 0,h,Wide.const s 0,fun _ => by simp⟩

theorem Short.signed (h : Short s a) : Signed s (fun x => (a x : ℤ)) := h.wide.signed

namespace Signed

theorem const (s : X → Word) (z : ℤ) : Signed s (fun _ => z) :=
  ⟨_,_,Wide.const s z.toNat,Wide.const s (-z).toNat,fun _ => by dsimp only; omega⟩

theorem change (h : Signed s f) (e : ∀ x, f x = g x) : Signed s g := (funext e) ▸ h

theorem lift (h : Signed s f) (w : Y → X) (hw : Space t (fun y => s (w y))) :
    Signed t (fun y => f (w y)) := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  exact ⟨_,_,ha.lift w hw,hb.lift w hw,fun y => e (w y)⟩

theorem pull (h : Signed s f) (w : Y → X) :
    Signed (fun y => s (w y)) (fun y => f (w y)) :=
  h.lift w (Space.id _)

theorem neg (h : Signed s f) : Signed s (fun x => -f x) := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  exact ⟨_,_,hb,ha,fun x => by simp only [e,neg_sub]⟩

theorem add (h : Signed s f) (k : Signed s g) : Signed s (fun x => f x + g x) := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  obtain ⟨_,_,hc,hd,r⟩ := k
  refine ⟨_,_,ha.add hc,hb.add hd,fun x => ?_⟩
  simp only [e,r]
  omega

theorem sub (h : Signed s f) (k : Signed s g) : Signed s (fun x => f x - g x) :=
  (h.add k.neg).change fun _ => (sub_eq_add_neg _ _).symm

theorem mul (h : Signed s f) (k : Signed s g) : Signed s (fun x => f x * g x) := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  obtain ⟨_,_,hc,hd,r⟩ := k
  refine ⟨_,_,(ha.mul hc).add (hb.mul hd),(ha.mul hd).add (hb.mul hc),fun x => ?_⟩
  simp only [e,r]
  push_cast
  ring

theorem lt_bit (h : Signed s f) (k : Signed s g) :
    Space s (fun x => [decide (f x < g x)]) := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  obtain ⟨_,_,hc,hd,r⟩ := k
  apply ((ha.add hd).lt_bit (hc.add hb)).change
  intro x
  simp only [List.cons.injEq,and_true,e,r]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem eq_bit (h : Signed s f) (k : Signed s g) :
    Space s (fun x => [decide (f x = g x)]) := by
  obtain ⟨_,_,ha,hb,e⟩ := h
  obtain ⟨_,_,hc,hd,r⟩ := k
  apply ((ha.add hd).eq_bit (hc.add hb)).change
  intro x
  simp only [List.cons.injEq,and_true,e,r]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem le_bit (h : Signed s f) (k : Signed s g) :
    Space s (fun x => [decide (f x ≤ g x)]) := by
  apply (h.lt_bit (k.add (const s 1))).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem zero_bit (h : Signed s f) : Space s (fun x => [decide (f x = 0)]) :=
  h.eq_bit (const s 0)

theorem of_bit {p : X → Bool} (h : Space s (fun x => [p x])) :
    Signed s (fun x => ((p x).toNat : ℤ)) := (Short.of_bit h).signed

theorem as_bit (h : Signed s f) : Space s (fun x => [decide (f x = 1)]) :=
  h.eq_bit (const s 1)

theorem cond {p : X → Bool} (hp : Space s (fun x => [p x])) (h : Signed s f)
    (k : Signed s g) : Signed s (fun x => if p x then f x else g x) := by
  apply (k.add ((of_bit hp).mul (h.sub k))).change
  intro x
  cases p x <;> simp

#print axioms lift
#print axioms mul
#print axioms sub
#print axioms lt_bit
#print axioms eq_bit
#print axioms cond
end Signed
end Bridge.Workspace
