import DividerSpineOutline
import DividerTree

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open scoped Classical
open DividerTree (Support)
variable {q : ℕ} {C D : Chain} {u v x y t : ℝ} {i j : Fin q} {p z : ℕ}

structure Cuts (C : Chain) (q : ℕ) where
  mark : Fin q → ℕ
  sorted : StrictMono mark
  within : ∀ i, mark i < C.n

namespace Cuts
variable (A : Cuts C q)

def gap (i : Fin q) (u v : ℝ) := -C.T*v-C.cut (A.mark i) u

def layer (p : ℕ) (u v : ℝ) :=
  (∀ i : Fin q, i.val < p → 0 ≤ A.gap i u v) ∧
  (∀ i : Fin q, p ≤ i.val → A.gap i u v ≤ 0)

theorem ordered (h : C.side u v) : StrictAnti (fun i => A.gap i u v) := by
  intro i j e
  exact sub_lt_sub_left (C.cut_order (A.sorted e) (A.within j) (C.side_max h)) _

theorem mix_gap (i : Fin q) (u v x y t : ℝ) :
    A.gap i (mix t u x) (mix t v y) = mix t (A.gap i u v) (A.gap i x y) := by
  unfold gap Chain.cut mix
  ring

theorem mix_layer (ht : t ∈ Set.Icc (0:ℝ) 1) (a : A.layer p u v) (b : A.layer p x y) :
    A.layer p (mix t u x) (mix t v y) := by
  constructor
  · intro i hi
    rw [A.mix_gap]
    simpa [mix] using mix_le ht (a.1 i hi) (b.1 i hi)
  · intro i hi
    rw [A.mix_gap]
    simpa [mix] using mix_le ht (a.2 i hi) (b.2 i hi)

theorem cover (h : C.side u v) : ∃ p ≤ q, A.layer p u v := by
  let S := Finset.univ.filter (fun i => A.gap i u v ≤ 0)
  by_cases he : S.Nonempty
  · obtain ⟨i,hi,le⟩ := Finset.exists_min_image S Fin.val he
    have a := (Finset.mem_filter.mp hi).2
    refine ⟨i.val,i.isLt.le,?_,?_⟩
    · intro j hj
      by_contra! b
      exact hj.not_ge (le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.le⟩))
    · intro j hj
      exact ((A.ordered h).antitone (show i ≤ j from hj)).trans a
  · refine ⟨q,le_refl _,?_,fun i hi => (i.isLt.not_ge hi).elim⟩
    intro i _
    by_contra! b
    exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.le⟩⟩

theorem two_layers (h : C.side u v) (a : A.layer p u v) (b : A.layer z u v)
    (e : p < z) (hz : z ≤ q) : ∃ i : Fin q, p = i.val ∧ z = i.val+1 ∧ A.gap i u v = 0 := by
  let i : Fin q := ⟨p,by omega⟩
  have g := le_antisymm (a.2 i le_rfl) (b.1 i e)
  refine ⟨i,rfl,?_,g⟩
  change z = p+1
  by_contra! ne
  let j : Fin q := ⟨p+1,by omega⟩
  have s : A.gap j u v < A.gap i u v := A.ordered h (show i < j by exact Nat.lt_succ_self p)
  exact (b.1 j (by change p+1 < z; omega)).not_gt (s.trans_eq g)

theorem seam (h : C.side u v) (e : A.gap i u v = 0) :
    A.layer i.val u v ∧ A.layer (i.val+1) u v := by
  have o := A.ordered h
  refine ⟨⟨fun j hj => ?_,fun j hj => ?_⟩,⟨fun j hj => ?_,fun j hj => ?_⟩⟩
  · exact e.ge.trans (o.antitone (show j ≤ i from Nat.le_of_lt hj))
  · exact (o.antitone (show i ≤ j from hj)).trans e.le
  · exact e.ge.trans (o.antitone (show j ≤ i from Nat.le_of_lt_succ hj))
  · exact (o.antitone (show i ≤ j from Nat.le_of_lt hj)).trans e.le

theorem seam_iff (h : C.side u v) (i : Fin q) :
    A.layer i.val u v ∧ A.layer (i.val+1) u v ↔ A.gap i u v = 0 :=
  ⟨fun z => le_antisymm (z.1.2 i le_rfl) (z.2.1 i (Nat.lt_succ_self _)), A.seam h⟩

theorem no_corner (h : C.side u v) (he : A.gap i u v = 0) (hf : A.gap j u v = 0) :
    i = j := (A.ordered h).injective (he.trans hf.symm)

theorem home (h : C.side u v) (a : A.layer (i.val+1) u v) : 1 < u ∧ v < 1/100 := by
  have b := C.beyond (A.within i) h (sub_nonneg.mp (a.1 i (Nat.lt_succ_self _)))
  exact ⟨(mid_bounds _).1.trans_le b.1,b.2⟩

theorem near_zero (h : C.side u v) (hu : u ≤ 1) : A.layer 0 u v := by
  refine ⟨fun _ ha => (Nat.not_lt_zero _ ha).elim,?_⟩
  intro i _
  by_contra! hz
  have b := C.beyond (A.within i) h (sub_nonneg.mp hz.le)
  exact ((mid_bounds _).1.trans_le b.1).not_ge hu

theorem disjoint_hinge {k : ℕ} (h : C.Attached k (-C.T*v) u) (hj : k ≤ C.n) (i : Fin q) :
    A.gap i u v ≠ 0 := by
  have b := C.rail_cut_sign (A.within i) hj h
  rcases le_or_gt k (A.mark i) with e|e
  · exact (sub_neg.mpr (b.1 e)).ne
  · exact (sub_pos.mpr (b.2 e)).ne'

theorem attached_layer {k : ℕ} (hk : k ≤ C.n) (h : C.Attached k (-C.T*v) u) :
    A.layer p u v ↔ ∀ i : Fin q, i.val < p ↔ A.mark i < k := by
  have b (i) := C.rail_cut_sign (A.within i) hk h
  constructor
  · intro g i
    constructor
    · exact fun e => lt_of_not_ge fun f => (b i).1 f |>.not_ge (sub_nonneg.mp (g.1 _ e))
    · exact fun e => lt_of_not_ge fun f => (b i).2 e |>.not_ge (sub_nonpos.mp (g.2 _ f))
  · intro g
    exact ⟨fun i e => (sub_pos.mpr ((b i).2 ((g i).mp e))).le,
      fun i e => (sub_neg.mpr ((b i).1 (not_lt.mp (mt (g i).mpr e.not_gt)))).le⟩

end Cuts

def index (s : Bool) : Support q → ℕ
  | none => 0
  | some (d,i) => if s = d then i.val+1 else 0

variable (A : Cuts C q) (B : Cuts D q)

def Panel (p : Support q) (u v : ℝ) := C.Frame D u v ∧
  A.layer (index false p) u v ∧ B.layer (index true p) v u

theorem convex {p : Support q} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a : Panel A B p u v) (b : Panel A B p x y) :
    Panel A B p (mix t u x) (mix t v y) :=
  ⟨C.mix_frame D ht a.1 b.1,A.mix_layer ht a.2.1 b.2.1,B.mix_layer ht a.2.2 b.2.2⟩

theorem partition : C.Frame D u v ↔ ∃ p, Panel A B p u v := by
  refine ⟨?_,fun ⟨_,h⟩ => h.1⟩
  intro h
  obtain ⟨p,hp,a⟩ := A.cover h.1
  obtain ⟨z,hz,b⟩ := B.cover h.2.1
  rcases p with _|p <;> rcases z with _|z
  · exact ⟨none,h,a,b⟩
  · exact ⟨some (true,⟨z,hz⟩),h,a,b⟩
  · exact ⟨some (false,⟨p,hp⟩),h,a,b⟩
  · have e := A.home (i:=⟨p,hp⟩) h.1 a
    have f := B.home (i:=⟨z,hz⟩) h.2.1 b
    linarith

def before (s : Bool) (i : Fin q) : Support q :=
  if h : i.val = 0 then none else some (s,⟨i.val-1,by omega⟩)

theorem index_before (s : Bool) (i : Fin q) : index s (before s i) = i.val := by
  unfold before
  split
  · simp [index, *]
  · simp only [index,ite_true]; omega

theorem other_before {s d : Bool} (ne : d ≠ s) (i : Fin q) :
    index d (before s i) = 0 := by
  unfold before; split <;> simp [index,ne]

theorem left_edge (i : Fin q) :
    Panel A B (before false i) u v ∧ Panel A B (some (false,i)) u v ↔
    -C.T*v = C.cut (A.mark i) u ∧ u ∈ Set.Icc (mid (A.mark i)) (C.exit (A.mark i)) := by
  simp only [Panel,index_before,other_before (by decide : true ≠ false)]
  constructor
  · rintro ⟨⟨h,a,_⟩,_,b,_⟩
    have e := sub_eq_zero.mp ((A.seam_iff h.1 i).mp ⟨a,b⟩)
    exact ⟨e,(C.chord_frame D (A.within i) e).mp h⟩
  · rintro ⟨e,m⟩
    have h := (C.chord_frame D (A.within i) e).mpr m
    have s := (A.seam_iff h.1 i).mpr (sub_eq_zero.mpr e)
    have f := B.near_zero h.2.1 (by linarith [(A.home (i:=i) h.1 s.2).2])
    exact ⟨⟨h,s.1,f⟩,h,s.2,f⟩

theorem right_edge (i : Fin q) (eq : C.w = D.w) :
    Panel A B (before true i) u v ∧ Panel A B (some (true,i)) u v ↔
    -D.T*u = D.cut (B.mark i) v ∧ v ∈ Set.Icc (mid (B.mark i)) (D.exit (B.mark i)) := by
  simp only [Panel,index_before,other_before (by decide : false ≠ true)]
  constructor
  · rintro ⟨⟨h,_,a⟩,_,_,b⟩
    have e := sub_eq_zero.mp ((B.seam_iff h.2.1 i).mp ⟨a,b⟩)
    exact ⟨e,(D.chord_frame C (B.within i) e).mp ((C.flip D eq).mp h)⟩
  · rintro ⟨e,m⟩
    have h := (C.flip D eq).mpr ((D.chord_frame C (B.within i) e).mpr m)
    have s := (B.seam_iff h.2.1 i).mpr (sub_eq_zero.mpr e)
    have f := A.near_zero h.1 (by linarith [(B.home (i:=i) h.2.1 s.2).2])
    exact ⟨⟨h,f,s.1⟩,h,f,s.2⟩

#print axioms partition
#print axioms convex
#print axioms left_edge
#print axioms right_edge
end FreeNet.Distributed.DividerSpine
