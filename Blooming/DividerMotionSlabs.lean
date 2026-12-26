import DividerMotionBall
import DividerTreeSides
import SquareRim
import ShellReferenceRoof

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs
open SaddleShell Set

variable {q : ℕ} {B : Type} {s t : Support q} {b c : B} {x : ℝ}

def rank : Support q → ℕ
  | none => q
  | some (false,i) => q-1-i.val
  | some (true,i) => q+1+i.val

theorem rank_le (s : Support q) : rank s ≤ 2*q := by
  rcases s with _|⟨(_|_),i⟩ <;> simp only [rank] <;> omega

theorem rank_inj : Function.Injective (rank (q := q)) := by
  rintro (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) h <;>
    simp only [rank,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at * <;> try omega
  all_goals simp_all
  omega

theorem rank_onto (k : ℕ) (hk : k ≤ 2*q) : ∃ s : Support q, rank s = k := by
  rcases lt_trichotomy k q with h|h|h
  · exact ⟨some (false,⟨q-1-k,by omega⟩),by simp [rank];omega⟩
  · exact ⟨none,h.symm⟩
  · exact ⟨some (true,⟨k-q-1,by omega⟩),by simp [rank];omega⟩

def next (s t : Support q) := rank s + 1 = rank t ∨ rank t + 1 = rank s
def order (s t : Support q) := next s t ∧ supportDepth s < supportDepth t

theorem orient (h : next s t) : order s t ∨ order t s := by
  rcases s with _|⟨(_|_),i⟩ <;> rcases t with _|⟨(_|_),j⟩ <;>
    simp only [order,next,rank,supportDepth] at * <;> omega

def link (m : B → Support q) : Panel q B → Panel q B → Prop
  | .inl s, .inl t => order s t
  | .inl s, .inr b => m b = s
  | .inr _, _ => False

def count (q : ℕ) : ℝ := (2*(q:ℝ)+1)
theorem count_pos (q : ℕ) : 0 < count q := by unfold count; positivity

def lo (s : Support q) := rank s / count q
def hi (s : Support q) := ((rank s:ℝ)+1)/count q
def band (s : Support q) : Set ℝ := Icc (lo s) (hi s)

theorem span (s : Support q) : 0 ≤ lo s ∧ lo s < hi s ∧ hi s ≤ 1 := by
  have hp := count_pos q
  have h : (rank s:ℝ) ≤ 2*q := by exact_mod_cast rank_le s
  unfold lo hi
  exact ⟨by positivity,div_lt_div_of_pos_right (by linarith) hp,
    (div_le_one hp).mpr (by unfold count;linarith)⟩

theorem hi_lo (h : rank s+1 = rank t) : hi s = lo t := by
  simp [hi,lo,← h]

theorem before (h : rank s < rank t) : hi s ≤ lo t := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h : (rank s:ℝ)+1 ≤ rank t)
    (count_pos q).le

theorem slab_cover (q : ℕ) (hx : x ∈ UnitRange) : ∃ s : Support q, x ∈ band s := by
  obtain ⟨j,hj,u,hu,he⟩ := Square.partition (show 0 < 2*q+1 by omega) hx
  have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
  obtain ⟨s,hs⟩ := rank_onto (q := q) (j.val-1) (by omega)
  have e : (j.val:ℝ) = rank s+1 := by exact_mod_cast (show j.val = rank s+1 by omega)
  have hc : ((2*q+1:ℕ):ℝ) = count q := by simp [count]
  rw [hc,e] at he
  rw [← he]
  refine ⟨s,?_,?_⟩
  · exact div_le_div_of_nonneg_right (by linarith [hu.1]) (count_pos q).le
  · exact div_le_div_of_nonneg_right (by linarith [hu.2]) (count_pos q).le

theorem meet (hs : x ∈ band s) (ht : x ∈ band t) (hne : s ≠ t) :
    next s t ∧ x = max (lo s) (lo t) := by
  have h (a b : Support q) (ha : x ∈ band a) (hb : x ∈ band b)
      (hl : rank a < rank b) : rank a+1 = rank b ∧ x = lo b ∧ lo a ≤ lo b := by
    have u := before hl
    have hx := le_antisymm (ha.2.trans u) hb.1
    have hn : (rank b:ℝ) ≤ rank a+1 :=
      (div_le_div_iff_of_pos_right (count_pos q)).mp (hb.1.trans ha.2)
    have h' : rank b ≤ rank a+1 := by exact_mod_cast hn
    exact ⟨by omega,hx,ha.1.trans hx.le⟩
  rcases lt_or_gt_of_ne (rank_inj.ne hne) with he|he
  · obtain ⟨h1,h2,h3⟩ := h _ _ hs ht he
    exact ⟨.inl h1,by rw [max_eq_right h3,h2]⟩
  obtain ⟨h1,h2,h3⟩ := h _ _ ht hs he
  exact ⟨.inr h1,by rw [max_eq_left h3,h2]⟩

theorem joint_band (h : next s t) : max (lo s) (lo t) ∈ band s ∩ band t := by
  have a := (span s).2.1.le
  have b := (span t).2.1.le
  refine ⟨⟨le_max_left _ _,max_le a ?_⟩,le_max_right _ _,max_le ?_ b⟩ <;>
    rcases h with h|h <;> linarith [hi_lo h]

structure Plan (m : B → Support q) extends Ports B where
  lower : ∀ b, lo (m b) < a b
  upper : ∀ j, b j < hi (m j)

def plan (m : B → Support q) {n : ℕ} (f : B → Fin n)
    (inj : ∀ b c, m b = m c → f b = f c → b = c) : Plan m := by
  let a := fun i => ((rank (m i):ℝ) + (2*((f i).val:ℝ)+1)/count n)/count q
  let d := fun i => ((rank (m i):ℝ) + (2*((f i).val:ℝ)+2)/count n)/count q
  have hn := count_pos n
  have hq := count_pos q
  have low (i : B) : lo (m i) < a i := by
    unfold lo a
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (by positivity)) hq
  have high (i : B) : d i < hi (m i) := by
    have h : ((f i).val:ℝ)+1 ≤ n := by exact_mod_cast (f i).isLt
    exact div_lt_div_of_pos_right (add_lt_add_right
      ((div_lt_one hn).mpr (by unfold count; linarith)) _) hq
  have less (i j : B) (h : m i = m j) (hij : (f i).val < (f j).val) : d i < a j := by
    have e : ((f i).val:ℝ)+1 ≤ (f j).val := by exact_mod_cast hij
    unfold d a
    rw [h]
    exact div_lt_div_of_pos_right (add_lt_add_right (div_lt_div_of_pos_right
      (by linarith) hn) _) hq
  refine ⟨⟨a,d,fun i => (span _).1.trans_lt (low i),?_,
    fun i => (high i).trans_le (span _).2.2,?_⟩,low,high⟩
  · intro i
    exact div_lt_div_of_pos_right (add_lt_add_right
      (div_lt_div_of_pos_right (by linarith) hn) _) hq
  · intro i j ne
    rcases lt_trichotomy (rank (m i)) (rank (m j)) with h|h|h
    · exact .inl ((high i).trans_le ((before h).trans (low j).le))
    · have e := rank_inj h
      have n' : (f i).val ≠ (f j).val := fun he => ne (inj _ _ e (Fin.ext he))
      exact (lt_or_gt_of_ne n').imp (less i j e) (less j i e.symm)
    · exact .inr ((high j).trans_le ((before h).trans (low i).le))

namespace Plan
variable {m : B → Support q} (H : Plan m) {X : Point} {i j : Panel q B}

def block : Panel q B → Set Point
  | .inl s => band s ×ˢ UnitRange ×ˢ UnitRange
  | .inr b => H.toPorts.block (some b)

theorem closed (i : Panel q B) : IsClosed (H.block i) := by
  cases i with
  | inl s => exact isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  | inr b => exact H.toPorts.closed_block (some b)

theorem support (h : X ∈ H.block (.inl s)) : X ∈ H.toPorts.block none :=
  ⟨⟨(span s).1.trans h.1.1,h.1.2.trans (span s).2.2⟩,h.2⟩

theorem body [Fintype B] : H.body = ⋃ i, H.block i := by
  rw [H.toPorts.cover]
  ext P
  simp only [mem_iUnion]
  constructor
  · rintro ⟨_|b,h⟩
    · obtain ⟨s,hs⟩ := slab_cover q h.1
      exact ⟨.inl s,hs,h.2⟩
    · exact ⟨.inr b,h⟩
  · rintro ⟨s|b,h⟩
    · exact ⟨none,H.support h⟩
    · exact ⟨some b,h⟩

theorem owner (hs : X ∈ H.block (.inl s)) (hb : X ∈ H.block (.inr b)) :
    m b = s := by
  have hx : X.1 ∈ Icc (H.a b) (H.b b) := hb.1
  rcases lt_trichotomy (rank (m b)) (rank s) with h|h|h
  · exact (((hx.2.trans_lt (H.upper b)).trans_le (before h)).not_ge hs.1.1).elim
  · exact rank_inj h
  · exact (((hs.1.2.trans (before h)).trans_lt (H.lower b)).not_ge hx.1).elim

theorem overlap (h : i ≠ j) (hi : X ∈ H.block i) (hj : X ∈ H.block j) :
    link m i j ∨ link m j i := by
  rcases i with s|b <;> rcases j with t|c
  · exact orient (meet hi.1 hj.1 (fun e => h (congrArg Sum.inl e))).1
  · exact .inl (H.owner hi hj)
  · exact .inr (H.owner hj hi)
  · have e : b = c := H.toPorts.unique_port (x := X.1) hi.1 hj.1
    exact (h (congrArg Sum.inr e)).elim

def seam : Panel q B → Panel q B → ℝ → ℝ → Point
  | .inl s, .inl t, u, p => (max (lo s) (lo t),u,p)
  | .inl _, .inr b, u, p => H.toPorts.attach b u p
  | .inr _, _, _, _ => 0

theorem common (h : link m i j) (hi : X ∈ H.block i) (hj : X ∈ H.block j) :
    ∃ u ∈ UnitRange, ∃ p ∈ UnitRange, X = H.seam i j u p := by
  rcases i with s|b
  · rcases j with t|c
    · have e := (meet hi.1 hj.1 (show s ≠ t by
        intro e; subst t; exact (lt_irrefl _ h.2))).2
      exact ⟨_,hi.2.1,_,hi.2.2,Prod.ext e rfl⟩
    · obtain ⟨u,hu,he⟩ := H.toPorts.on_attach hj ((H.toPorts.seam hj).mp (H.support hi))
      exact ⟨u,hu,_,hi.2.2,he⟩
  · contradiction

theorem on_both (h : link m i j) {u p : ℝ} (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    H.seam i j u p ∈ H.block i ∩ H.block j := by
  rcases i with s|b
  · rcases j with t|c
    · have k := joint_band (s:=s) (t:=t) h.1
      exact ⟨⟨k.1,hu,hp⟩,k.2,hu,hp⟩
    · change m c = s at h
      subst s
      have hx := LeafRef.attached H.toPorts c (p := p) hu
      exact ⟨⟨⟨(H.lower c).le.trans hx.1,hx.2.trans (H.upper c).le⟩,
        ⟨zero_le_one,le_rfl⟩,hp⟩,hx,
        ⟨le_rfl,le_add_of_nonneg_right (H.toPorts.tent_nonneg _ _)⟩,hp⟩
  · contradiction

end Plan
#print axioms plan
#print axioms Plan.common
#print axioms Plan.on_both
end FreeNet.Distributed.DividerTree.Slabs
