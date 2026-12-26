import SolverLevelCode
import SolverShortSize

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom
open Emit (ones ones_length)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {z : ∀ x, Fin (n x) → ℝ}

def VectorRead (s : X → Word) (z : ∀ x, Fin (n x) → ℝ) : Prop :=
  ∀ {Y : Type} {t : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y))),
    Space t (fun y => s (x y)) → Short t (fun y => (i y).val) →
      Nonempty (LevelCode t (fun y => z (x y) (i y)))

namespace VectorRead

theorem lift (h : VectorRead s z) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : VectorRead u (fun y => z (x y)) :=
  fun y i e hi => h (x ∘ y) i (ctx.lift y e) hi

theorem uniform (hn : Space s (fun x => ones (n x))) {d : ((x : X) × Fin (n x)) → ℕ}
    (hd : Short (Polar.request s n) d) :
    ∃ D, Short s D ∧ ∀ x i, d ⟨x,i⟩ ≤ D x := by
  obtain ⟨w,hw,e⟩ := hd
  obtain ⟨c,k,b⟩ := hw.length
  have full := Short.two_pow (((Space.id s).pair hn).map (Short.unary_power c k))
  refine ⟨_,full,fun x i => ?_⟩
  rw [← e]
  apply (counter_bound _).le.trans
  apply Nat.pow_le_pow_right (by decide)
  apply (b ⟨x,i⟩).trans
  apply powerBound_mono
  simp only [Polar.request,pairWords_length,ones_length]
  have := i.isLt
  omega

theorem realize (read : VectorRead s z) (hn : Space s (fun x => ones (n x))) :
    ∃ M N c a, Short s M ∧ Short s N ∧ Walk.Entries s c ∧ Short s a ∧
      ∀ x (i : Fin (n x)), Polar.point (n x) (M x) (N x) (c x) (a x) i.val = z x i := by
  have h : Space (Polar.request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  obtain ⟨A⟩ := read Sigma.fst (fun a => a.2) h.fstField (Short.ofUnary h.sndField)
  obtain ⟨D,hd,le⟩ := uniform hn A.degree
  have polys : Companion.Family (k:=n) s (fun x i => A.p ⟨x,i⟩) := by
    apply Companion.Family.ofFin (k:=n) (Short.ofUnary hn)
    intro Y t x i ctx hi
    have bit := Space.onesOfShort hi (hn.lift x ctx) (fun y => (i y).isLt.le)
    exact A.coeff.lift (fun y => ⟨x y,i y⟩) (ctx.pair bit)
  have vals (f : ((x : X) × Fin (n x)) → ℕ) (hf : Short (Polar.request s n) f) :
      Polar.AxisValues s (k:=n) (fun x i => f ⟨x,i⟩) := by
    intro Y t x i ctx hi
    have bit := Space.onesOfShort hi (hn.lift x ctx) (fun y => (i y).isLt.le)
    exact hf.lift (fun y => ⟨x y,i y⟩) (ctx.pair bit)
  let v (x : X) (j : ℕ) := if h : j < n x then z x ⟨j,h⟩ else 0
  obtain ⟨M,N,c,a,hm,hN,hc,ha,eq⟩ := Polar.realize_tuple (z:=v)
    (P:=fun x i => A.p ⟨x,i⟩) hn hd polys (vals _ A.degree)
    (fun x i => A.bound ⟨x,i⟩) (fun x i => A.nz ⟨x,i⟩)
    (fun x i => (A.bound ⟨x,i⟩).trans (le x i)) (vals _ A.slot)
    (fun x i => by rw [show v x i.val = z x i by simp [v]]; exact A.spec ⟨x,i⟩)
  refine ⟨M,N,c,a,hm,hN,hc,ha,fun x i => ?_⟩
  rw [eq x i.val i.isLt]
  simp [v]

#print axioms realize
end VectorRead
end
end Bridge.Workspace
