import SolverContactRadiusBound
import SolverContactRadiusProjection

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (project)
open Bridge.Emit (ones)
noncomputable section

variable {m n : ℕ} {P : Term} {x y : Fin n → ℝ} {a b r t : ℝ}

theorem safe_mono (good : Safe n P a) (le : a ≤ r) : Safe n P r := by
  intro u
  have g := good u
  have sub : Ioo r u ⊆ Ioo a u := fun _ h => ⟨le.trans_lt h.1,h.2⟩
  exact ⟨g.comp,g.cont,isOpen_Ioo,fun z hz => g.localOpen z (sub hz),
    fun z hz => g.gap z (sub hz)⟩

def tag (P : Term) (b : ℝ) (x : Fin n → ℝ) :=
  connectedComponentIn (level n P b) (up x b)

def inner (n : ℕ) (P : Term) (r : ℝ) := cut (locus n P) (penalty 0) r

theorem anchor (h : NoMin n P r) (hx : x ∈ locus n P) :
    ∃ z ∈ inner n P r, part n P z = part n P x := by
  obtain ⟨z,hz,le⟩ := (h.tail hx).seed
  exact ⟨z,⟨pathComponentIn_subset hz,le⟩,pathComponentIn_congr hz⟩

theorem active_iff (good : Safe (n+1) (extra n P) r) (hb : r < b)
    (hx : x ∈ inner n P r) (ht : t ≤ r) (z : Fin n → ℝ) :
    z ∈ cut (part n P x) (penalty 0) t ↔
      z ∈ inner n P t ∧ up z b ∈ tag P b x := by
  have lift (hz : z ∈ inner n P t) : z ∈ inner n P r :=
    ⟨hz.1,show penalty 0 z ≤ r from le_trans hz.2 ht⟩
  constructor
  · intro h
    have hz : z ∈ inner n P t := ⟨pathComponentIn_subset h.1,h.2⟩
    exact ⟨hz,(truncate good hx (lift hz) hb).mp h.1⟩
  · rintro ⟨hz,hit⟩
    exact ⟨(truncate good hx (lift hz) hb).mpr hit,hz.2⟩

def nearby (le : m ≤ n) (P : Term) (R S L : ℕ) (b : ℝ)
    (A B : Set (Fin (n+1) → ℝ)) :=
  ∃ z ∈ inner n P (2^R), up z b ∈ A ∧
    ∃ w ∈ inner n P (2^S), up w b ∈ B ∧
      score (project le) (project le) (z,w) < (2^L : ℝ)⁻¹

theorem nearby_iff {R S L : ℕ} (le : m ≤ n)
    (good : Safe (n+1) (extra n P) r) (hb : r < b)
    (hr : (2^R : ℝ) ≤ r) (hs : (2^S : ℝ) ≤ r)
    (hx : x ∈ inner n P r) (hy : y ∈ inner n P r) :
    same le P R S L x y ↔ nearby le P R S L b (tag P b x) (tag P b y) := by
  constructor
  · rintro ⟨z,hz,w,hw,dist⟩
    obtain ⟨hz,tz⟩ := (active_iff good hb hx hr z).mp hz
    obtain ⟨hw,tw⟩ := (active_iff good hb hy hs w).mp hw
    exact ⟨z,hz,tz,w,hw,tw,dist⟩
  · rintro ⟨z,hz,tz,w,hw,tw,dist⟩
    exact ⟨z,(active_iff good hb hx hr z).mpr ⟨hz,tz⟩,
      w,(active_iff good hb hy hs w).mpr ⟨hw,tw⟩,dist⟩

def size (k : ℕ) := (2:ℝ)^(2^k : ℕ)

structure Plan (le : m ≤ n) (P : Term) (k R S L : ℕ) : Prop where
  base : NoMin n P (size k)
  safe : Safe (n+1) (extra n P) (size k)
  hr : (2^R : ℝ) ≤ size k
  hs : (2^S : ℝ) ≤ size k
  contact : Test le P P R S L

theorem size_step (k : ℕ) : size k < size (k+1) :=
  pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))

theorem Plan.incident {R S L k : ℕ} {le : m ≤ n}
    (plan : Plan le P k R S L)
    (hx : x ∈ inner n P (size k)) (hy : y ∈ inner n P (size k)) :
    let B := size (k+1)
    Signs.incident (project le '' part n P x) (project le '' part n P y) ↔
      nearby le P R S L B (tag P B y) (tag P B x) ∨
      nearby le P R S L B (tag P B x) (tag P B y) := by
  exact or_congr
    ((plan.contact y hy.1 x hx.1).trans
      (nearby_iff le plan.safe (size_step _) plan.hr plan.hs hy hx))
    ((plan.contact x hx.1 y hy.1).trans
      (nearby_iff le plan.safe (size_step _) plan.hr plan.hs hx hy))

theorem plan_space {X : Type} {s : X → Word} {n m : X → ℕ} {P : X → Term}
    (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (le : ∀ x, m x ≤ n x) :
    ∃ k R S L : X → ℕ, Space s (fun x => ones (k x)) ∧
      Short s R ∧ Short s S ∧ Short s L ∧ ∀ x, Plan (le x) (P x) (k x) (R x) (S x) (L x) := by
  obtain ⟨R,S,L,hr,hs,hl,test⟩ := ordered_space hn hm hp hp le
  obtain ⟨d,hd,hf⟩ := floor_space hn hp
  obtain ⟨e,he,hg⟩ := safe_space hn.unarySucc (extra_space hn hp)
  obtain ⟨w,hw,ew⟩ := (((hr.add hs).add hd).add he).add (Short.const s 2)
  refine ⟨fun x => (w x).length,R,S,L,hw.unaryLength,hr,hs,hl,fun x => ?_⟩
  have width : R x + S x + d x + e x + 2 < 2^(w x).length :=
    lt_of_eq_of_lt (ew x).symm (Bridge.Controller.value_bound _)
  have enough (i : ℕ) (hi : i ≤ 2^(w x).length) : (2^i : ℝ) ≤ size (w x).length :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  exact ⟨(hf x).increase (enough _ (by change d x + 2 ≤ _; omega)),
    safe_mono (hg x) (enough _ (by omega)),enough _ (by omega),enough _ (by omega),test x⟩

#print axioms Plan.incident
#print axioms plan_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
