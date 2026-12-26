import DividerMotionRoof
import ShellReferenceBlade

noncomputable section
namespace SaddleShell.DividerMotion
open Set LeafRef
variable {n : ℕ} {j k : Fin (n+1)} {u p x : ℝ} {P : Point}

structure Inner (k : Fin (n+1)) : Prop where
  left : 2 ≤ k.val
  right : k.val < n

theorem Inner.size (h : Inner k) : 2 ≤ n := h.left.trans h.right.le
theorem Inner.ne (h : Inner k) : k ≠ 0 := by
  intro he
  have a := h.left
  simp [he] at a

namespace Hut
variable (A : Hut)

def atX (j : Fin (n+1)) (u : ℝ) := topX A.ref () n (LeafRef.run j u)
def edge (j : Fin (n+1)) (u p : ℝ) : Point :=
  if j = 0 then ((A.ref.attach () u p).1,A.base (A.ref.attach () u p).1,p)
  else (A.atX j u,A.top (A.atX j u),p)

theorem normalize_edge (hn : 2 ≤ n) (j : Fin (n+1)) (u p : ℝ) :
    A.normal (A.edge j u p) = (outline A.ref () hn).edge j u p := by
  by_cases hj : j = 0
  · simp [edge,hj,bottom,normal,Ports.attach]
  simp only [edge,hj,ite_false,outline,LeafRef.top,atX,normal,Hut.top,Prod.mk.injEq]
  exact ⟨trivial,by ring,trivial⟩

theorem in_block (hn : 2 ≤ n) (j : Fin (n+1)) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    A.edge j u p ∈ A.block := by
  by_cases hj : j = 0
  · rw [edge,ite_eq_left hj]
    exact ⟨attached _ _ (p := p) hu,⟨le_rfl,A.below _⟩,hp⟩
  rw [edge,ite_eq_right hj]
  exact ⟨topX_in A.ref () hn (run_range hj hu),⟨A.below _,le_rfl⟩,hp⟩

theorem subrange (h : Inner j) (hu : u ∈ UnitRange) :
    A.atX j u ∈ A.interior := by
  have lo : (2:ℝ) ≤ j.val := by exact_mod_cast h.left
  have hi : (j.val:ℝ) < n := by exact_mod_cast h.right
  have a := topX_anti A.ref () h.size
    (show LeafRef.run j u < n+1 by unfold LeafRef.run; linarith [hu.2])
  have b := topX_anti A.ref () h.size
    (show 1 < LeafRef.run j u by unfold LeafRef.run; linarith [hu.1])
  rw [topX_finish _ _ h.size] at a
  rw [topX_start] at b
  exact ⟨a,b⟩

theorem falls (h : Inner j) : A.atX j 1 < A.atX j 0 :=
  topX_anti A.ref () h.size (show LeafRef.run j 0 < LeafRef.run j 1 by simp [LeafRef.run])

def child (h : Inner j) : Hut where
  ref := ⟨fun _ => A.atX j 1,fun _ => A.atX j 0,
    fun _ => (A.ref.left ()).trans (A.subrange h ⟨zero_le_one,le_rfl⟩).1,
    fun _ => A.falls h,
    fun _ => (A.subrange h ⟨le_rfl,zero_le_one⟩).2.trans (A.ref.right ()),
    fun i k he => (he (Subsingleton.elim i k)).elim⟩
  base := A.top
  cont := A.continuous

theorem nested (h : Inner j) : (A.child h).band ⊆ A.interior :=
  fun _ hx => ⟨(A.subrange h ⟨zero_le_one,le_rfl⟩).1.trans_le hx.1,
    hx.2.trans_lt (A.subrange h ⟨le_rfl,zero_le_one⟩).2⟩

theorem separates (h : Inner j) (g : Inner k) (a : x ∈ (A.child h).band)
    (b : x ∈ (A.child g).band) (hlt : j.val < k.val) : k = j+1 := by
  have he : A.atX j 1 ≤ A.atX k 0 := a.1.trans b.2
  have d : LeafRef.run k 0 ≤ LeafRef.run j 1 := le_of_not_gt (fun e => he.not_gt (topX_anti A.ref () h.size e))
  unfold LeafRef.run at d
  rw [add_zero] at d
  have n : k.val ≤ j.val + 1 := by exact_mod_cast d
  exact (next_iff g.ne).mpr (by omega)

theorem affine (h : Inner j) (hu : u ∈ UnitRange) :
    A.atX j u = u*A.atX j 1 + (1-u)*A.atX j 0 := by
  have lo : (2:ℝ) ≤ j.val := by exact_mod_cast h.left
  simp only [atX,topX,step,LeafRef.run,
    min_eq_right (by linarith [hu.1] : (2:ℝ) ≤ j.val+u),
    min_eq_right (by linarith : (2:ℝ) ≤ j.val+1),
    min_eq_right (by linarith : (2:ℝ) ≤ j.val+0)]
  ring

theorem reverses (l : ℕ) (h : Inner j) (hu : u ∈ UnitRange) (p : ℝ) :
    A.edge j u p = (A.child h).edge (0 : Fin (l+1)) (1-u) p := by
  have e : ((A.child h).ref.attach () (1-u) p).1 = A.atX j u := by
    change (1-(1-u))*A.atX j 1 + (1-u)*A.atX j 0 = _
    rw [A.affine h hu,sub_sub_cancel]
  rw [edge,ite_eq_right h.ne,edge,ite_eq_left rfl,e]
  rfl

theorem over (h : Inner j) (u : ℝ) :
    A.atX j u ∈ (A.child h).interior ↔ 0 < u ∧ u < 1 := by
  change A.atX j 1 < A.atX j u ∧ A.atX j u < A.atX j 0 ↔ _
  have e (s t : ℝ) : A.atX j s < A.atX j t ↔ t < s := by
    constructor
    · intro hm
      by_contra! hn
      exact hm.not_ge ((topX_anti A.ref () h.size).antitone
        (show LeafRef.run j s ≤ LeafRef.run j t from add_le_add_right hn _))
    exact fun hm => topX_anti A.ref () h.size (show LeafRef.run j t < LeafRef.run j s from
      add_lt_add_right hm _)
  rw [e,e,and_comm]

theorem bottom {l : ℕ} (hp : P ∈ A.block) (he : P.2.1 = A.base P.1) :
    ∃ u ∈ UnitRange, P = A.edge (0 : Fin (l+1)) u P.2.2 := by
  obtain ⟨u,hu,eq⟩ := attach_onto A.ref () hp.1 P.2.2
  exact ⟨u,hu,by rw [edge,ite_eq_left rfl,eq]; exact Prod.ext rfl (Prod.ext he rfl)⟩

end Hut
#print axioms Hut.reverses
#print axioms Hut.separates
end SaddleShell.DividerMotion
