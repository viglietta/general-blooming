import SolverSweepJoin
import SolverPolyDegree
import SolverThomCount

namespace FiniteDrawing.FiniteZero.Sweep
open Thom Set Filter Topology
noncomputable section

structure Band (q : Poly) where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  lo_root : q.eval lo = 0
  hi_root : q.eval hi = 0
  clear : ∀ v ∈ Ioo lo hi, q.eval v ≠ 0

variable {q : Poly} {X : Type} [MetricSpace X] {K : Set X} {h : X → ℝ}

def RegularAway (K : Set X) (h : X → ℝ) (q : Poly) :=
  ∀ a b : ℝ, a < b → (∀ v ∈ Ioo a b, q.eval v ≠ 0) → Regular K h (Ioo a b)

namespace Band

def levels (b : Band q) := if b.lo < b.hi then Ioo b.lo b.hi else {b.lo}

def cut {v : ℝ} (hv : q.eval v = 0) : Band q :=
  ⟨v,v,le_rfl,hv,hv,fun _ h => False.elim (lt_irrefl _ (h.1.trans h.2))⟩

@[ext] theorem ext {a b : Band q} (l : a.lo = b.lo) (r : a.hi = b.hi) : a = b := by
  cases a
  cases b
  congr

theorem cut_levels {v : ℝ} (hv : q.eval v = 0) : (cut hv).levels = {v} := by
  simp [cut,levels]

theorem connected (b : Band q) : IsConnected b.levels := by
  unfold levels
  split
  · exact isConnected_Ioo ‹_›
  · exact isConnected_singleton

theorem closed_bounds (b : Band q) : b.levels ⊆ Icc b.lo b.hi := by
  unfold levels
  split
  · exact Ioo_subset_Icc_self
  · exact singleton_subset_iff.mpr ⟨le_rfl,b.le⟩

theorem aligned (a b : Band q) : a = b ∨ a.hi ≤ b.lo ∨ b.hi ≤ a.lo := by
  by_cases left : a.hi ≤ b.lo
  · exact .inr (.inl left)
  by_cases right : b.hi ≤ a.lo
  · exact .inr (.inr right)
  left
  apply ext
  · apply le_antisymm
    · exact le_of_not_gt fun lt => b.clear _ ⟨lt,not_le.mp right⟩ a.lo_root
    · exact le_of_not_gt fun lt => a.clear _ ⟨lt,not_le.mp left⟩ b.lo_root
  · apply le_antisymm
    · exact le_of_not_gt fun lt => a.clear _ ⟨not_le.mp right,lt⟩ b.hi_root
    · exact le_of_not_gt fun lt => b.clear _ ⟨not_le.mp left,lt⟩ a.hi_root

theorem roots (nz : q ≠ 0) :
    {v | q.eval v = 0}.Finite ∧ {v | q.eval v = 0}.ncard ≤ natDegree q := by
  have all := root_count (d:=natDegree q) (f:=q.coeff) ⟨_,le_rfl,lc_ne nz⟩
  simpa only [← eval_value (le_refl (natDegree q))] using all

def code (a : Band q) : {v : ℝ // q.eval v = 0} × Bool :=
  (⟨a.lo,a.lo_root⟩,decide (a.lo < a.hi))

theorem code_injective (q : Poly) : Function.Injective (code (q:=q)) := by
  intro a b eq
  have lo : a.lo = b.lo := congrArg (fun p => p.1.val) eq
  have same : a.lo < a.hi ↔ b.lo < b.hi := by
    simpa [code] using congrArg Prod.snd eq
  rcases aligned a b with e|l|r
  · exact e
  · have ha := le_antisymm a.le (l.trans_eq lo.symm)
    have hb := le_antisymm b.le (not_lt.mp (mt same.mpr (not_lt.mpr ha.ge)))
    exact ext lo (ha.symm.trans (lo.trans hb))
  · have hb := le_antisymm b.le (r.trans_eq lo)
    have ha := le_antisymm a.le (not_lt.mp (mt same.mp (not_lt.mpr hb.ge)))
    exact ext lo (ha.symm.trans (lo.trans hb))

theorem finite (nz : q ≠ 0) : Finite (Band q) := by
  let _ : Finite {v : ℝ // q.eval v = 0} := (roots nz).1
  exact Finite.of_injective _ (code_injective q)

instance [NeZero q] : Finite (Band q) := finite (NeZero.ne q)

theorem card (nz : q ≠ 0) : Nat.card (Band q) ≤ natDegree q * 2 := by
  let _ : Finite {v : ℝ // q.eval v = 0} := (roots nz).1
  have bd := Nat.card_le_card_of_injective _ (code_injective q)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at bd
  exact bd.trans (Nat.mul_le_mul_right _ (roots nz).2)

theorem bracket (nz : q ≠ 0) {l v r : ℝ}
    (hl : q.eval l = 0) (hr : q.eval r = 0) (lv : l ≤ v) (vr : v ≤ r) :
    ∃ b : Band q, v ∈ b.levels := by
  by_cases z : q.eval v = 0
  · exact ⟨cut z,by simp [cut_levels]⟩
  have fin := (roots nz).1
  obtain ⟨a,ha,top⟩ := (fin.inter_of_left (Iic v)).isCompact.exists_isMaxOn
    ⟨l,hl,lv⟩ continuousOn_id
  obtain ⟨b,hb,bot⟩ := (fin.inter_of_left (Ici v)).isCompact.exists_isMinOn
    ⟨r,hr,vr⟩ continuousOn_id
  have lt : a < v := lt_of_le_of_ne ha.2 (fun e => z (e ▸ ha.1))
  have gt : v < b := lt_of_le_of_ne hb.2 (fun e => z (e.symm ▸ hb.1))
  have clear : ∀ t ∈ Ioo a b, q.eval t ≠ 0 := by
    intro t ht e
    rcases le_total t v with l|r
    · exact (not_le.mpr ht.1) (top (show t ∈ _ ∩ Iic v from ⟨e,l⟩))
    · exact (not_le.mpr ht.2) (bot (show t ∈ _ ∩ Ici v from ⟨e,r⟩))
  exact ⟨⟨a,b,(lt.trans gt).le,ha.1,hb.1,clear⟩,by simp [levels,lt,gt,lt.trans gt]⟩

end Band
end
#print axioms Band.card
#print axioms Band.bracket
end FiniteDrawing.FiniteZero.Sweep
