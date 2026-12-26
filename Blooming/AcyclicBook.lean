import AcyclicEscape
import AcyclicStress

noncomputable section
namespace TriangleTree.Book
open SaddleMount SaddleMount.AcyclicStress
variable {ι : Type} {P : ι → Face}

def Shut (P : ι → Face) : Prop :=
  ∃ i j a b, i ≠ j ∧ 0 < a ∧ (P j).lo = (P i).lo ∧
    (P j).hi = (P i).hi ∧ (P j).apex = (P i).atPoint ⟨a,b⟩

theorem shut_hit (h : Shut P) : ¬ Safe P := by
  obtain ⟨i,j,a,b,ne,ha,h₁,h₂,h₃⟩ := h
  let d := 1+a+|b|
  have hd : 0 < d := by unfold d; positivity
  let t := (1/4)/d
  have ht : 0 < t := by unfold t; positivity
  have e : t*d = 1/4 := div_mul_cancel₀ _ hd.ne'
  unfold d at e
  have bounds := abs_le.mp (le_refl |b|)
  have lo := mul_le_mul_of_nonneg_left bounds.1 ht.le
  have hi := mul_le_mul_of_nonneg_left bounds.2 ht.le
  have m := mul_pos ht ha
  have n := mul_nonneg ht.le (abs_nonneg b)
  intro safe
  apply safe i j ne ⟨t*a,1/2+t*b⟩ ⟨t,1/2⟩
  · constructor <;> dsimp <;> linarith
  · exact m
  · constructor <;> dsimp <;> linarith
  · exact ht
  · unfold Face.atPoint at *
    rw [h₁,h₂,h₃]
    ext <;> simp [Prod.smul_fst,Prod.smul_snd] <;> ring

variable {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R]
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

structure Machine (E L R J K : Type) [Fintype E] [Fintype L] [Fintype R]
    [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] where
  G : Guards E L R
  A : Wing L J
  B : Wing R K
  leftMean : ∀ j, ∑ e, G.p e * A.axis j (G.l e) = 0
  rightMean : ∀ k, ∑ e, G.p e * B.axis k (G.r e) = 0

namespace Machine
variable (D : Machine E L R J K) (α : J → ℝ) (β : K → ℝ) (z : ℝ)

def slack := min D.G.margin (1/4)

theorem slack_pos : 0 < D.slack := lt_min D.G.margin_pos (by norm_num)

def gap (e : E) :=
  lift D.A.axis α (D.G.l e) + lift D.B.axis β (D.G.r e) - z

def wall (α : J → ℝ) (β : K → ℝ) (z : ℝ) :=
  (∃ j, 1 ≤ |α j|) ∨ (∃ k, 1 ≤ |β k|) ∨ 1 ≤ z

theorem compression (hz : 0 ≤ z) (w : wall α β z) :
    ∃ e, D.gap α β z e < -D.slack := by
  have h := min_le_left D.G.margin ((1:ℝ)/4)
  have joint (W : (∃ j, 1 ≤ |α j|) ∨ (∃ k, 1 ≤ |β k|)) :
      ∃ e, D.gap α β z e < -D.slack := by
    obtain ⟨e,he⟩ := barrier D.G D.A D.B α β D.leftMean D.rightMean W
    exact ⟨e,by unfold gap slack; linarith only [h,hz,he]⟩
  rcases w with a|b|endpt
  · exact joint (.inl a)
  · exact joint (.inr b)
  by_contra! safe
  have hmean : ∑ e, D.G.p e * D.gap α β z e = -z := by
    simp only [gap,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [lift_center D.G.p D.G.l D.A.axis α D.leftMean,
      lift_center D.G.p D.G.r D.B.axis β D.rightMean,← Finset.sum_mul,D.G.mass]
    ring
  have bad : ∑ e, D.G.p e * (-D.slack) ≤ ∑ e, D.G.p e * D.gap α β z e :=
    Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (safe e) (D.G.pos.le.trans (D.G.floor e))
  rw [hmean,← Finset.sum_mul,D.G.mass] at bad
  unfold slack at bad
  linarith only [bad,endpt,min_le_right D.G.margin ((1:ℝ)/4)]

def Check (t : Trial P) (e : E) :=
  ∀ x, t.F x = 0 → (∀ i, |x i| ≤ 1/12) → ∃ f g : ℝ, 0 ≤ f ∧ 0 ≤ g ∧
    |t.first * (t.X x).a - (f - D.gap α β z e / 2 - D.slack/16)| ≤ D.slack/8 ∧
    |t.second * (t.Y x).a - (g - D.gap α β z e / 2 - D.slack/16)| ≤ D.slack/8

theorem guard_hit (hz : 0 ≤ z) (w : wall α β z)
    (check : ∀ e, ∃ t : Trial P, D.Check α β z t e) : ¬ Safe P := by
  obtain ⟨e,h⟩ := D.compression α β z hz w
  obtain ⟨t,c⟩ := check e
  apply t.collision
  intro x eq b
  obtain ⟨_,_,f,g,i,j⟩ := c x eq b
  constructor <;> linarith only [h,f,g,abs_le.mp i,abs_le.mp j,D.slack_pos]

def box (α : J → ℝ) (β : K → ℝ) (z : ℝ) :=
  (∀ j, |α j| ≤ 1) ∧ (∀ k, |β k| ≤ 1) ∧ 0 ≤ z ∧ z ≤ 1

def inside (α : J → ℝ) (β : K → ℝ) (z : ℝ) :=
  (∀ j, |α j| < 1) ∧ (∀ k, |β k| < 1) ∧ 0 < z ∧ z < 1

end Machine

open FreeNet FreeNet.Distributed Machine
open FreeNet.Distributed.Twelve (padded selector marked init Bits Rows)

variable {U B : Type} [Finite B] [TopologicalSpace U] [PreconnectedSpace U]

theorem necessary {n : ℕ} (I : SingleCut.Instance n) (D : Machine E L R J K)
    (F : U → ι → Face) (safe : ∀ x, Safe (F x))
    (p : U → Room (Bits I) (Rows I)) (hc : Continuous p)
    (cost : B → U → ℝ) (ce : ∀ j, Continuous (cost j))
    (α : U → J → ℝ) (β : U → K → ℝ) (z : U → ℝ)
    (ca : ∀ j, Continuous fun x => α x j) (cb : ∀ k, Continuous fun x => β x k)
    (cz : Continuous z)
    (shut : ∀ x, z x = 0 → Shut (F x))
    (checks : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) →
      ∀ e, ∃ t : Trial (F x), D.Check (α x) (β x) (z x) t e)
    (tail : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) →
      ∀ j, cost j x = 10000 → ∃ t : Trial (F x), TerminalTest t (cost j x))
    (logic : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) →
      ¬ misses (padded I) (selector I) (marked I) (p x) → ∃ t : Trial (F x), LogicTest t)
    {s t : U} (hs : ClosedBox (p s)) (bs : within cost s)
    (ws : box (α s) (β s) (z s)) (ha : Completes (bits (p s)) (init I))
    (ht : ¬ (Interior (p t) ∧ below cost t ∧ inside (α t) (β t) (z t))) :
    I.canReverse := by
  have cl : IsClosed {x | within cost x} := by
    simp only [within,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (ce i) continuous_const
  have op : IsOpen {x | below cost x} := by
    simp only [below,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (ce i) continuous_const
  have base : IsClosed {x | box (α x) (β x) (z x)} := by
    simp only [box,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le (ca j).abs continuous_const).inter
      ((isClosed_iInter fun k => isClosed_le (cb k).abs continuous_const).inter
        ((isClosed_le continuous_const cz).inter (isClosed_le cz continuous_const)))
  have mid : IsOpen {x | inside (α x) (β x) (z x)} := by
    simp only [inside,Set.ofPred_and,Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt (ca j).abs continuous_const).inter
      ((isOpen_iInter_of_finite fun k => isOpen_lt (cb k).abs continuous_const).inter
        ((isOpen_lt continuous_const cz).inter (isOpen_lt cz continuous_const)))
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    hc ((box_closed hc).inter (cl.inter base)) ((inside_open hc).inter (op.inter mid))
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs,ws⟩ ha ht
  · intro x h
    obtain ⟨a,b,c,d⟩ := h.2.2
    exact ⟨Interior.closed h.1,fun j => (h.2.1 j).le,fun j => (a j).le,
      fun k => (b k).le,c.le,d.le⟩
  · exact fun _ h => h.1
  · intro x h out ok
    obtain ⟨a,b,c⟩ := h
    have w : ¬ Machine.wall (α x) (β x) (z x) := fun H =>
      D.guard_hit _ _ _ c.2.2.1 H (checks x a b c) (safe x)
    unfold Machine.wall at w
    push Not at w
    apply out
    refine ⟨ok,fun j => (b j).lt_of_ne ?_,w.1,w.2.1,
      c.2.2.1.lt_of_ne (fun eq => shut_hit (shut x eq.symm) (safe x)),w.2.2⟩
    intro eq
    obtain ⟨T,H⟩ := tail x a b c j eq
    rw [eq] at H
    exact fan_hit T H (safe x)
  · intro x h
    by_contra bad
    obtain ⟨T,H⟩ := logic x h.1 h.2.1 h.2.2 bad
    exact logic_hit T H (safe x)

#print axioms necessary
#print axioms shut_hit
end TriangleTree.Book
