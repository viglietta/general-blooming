import SolverTriangularSolve

namespace Bridge.Workspace.Triangular.Menu
open Complexity Rewrite FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
noncomputable section

def pad (i : ℕ) : Menu i where
  count := 1
  deg := 1
  eqn _ _ v := v
  grid _ H g := (digits H g i : ℤ)
  degree _ _ _ := .coord _
  sample _ _ _ := by simp

def padded {k : ℕ} (m : Book k) : Book k := fun i => (m i).union (pad i.val)

def Prefix {k : ℕ} (m : Book k) (z : ℕ → ℝ) (r : ℕ) :=
  ∀ j : Fin k, j.val < r → (m j).Root (prev j.val z) (z j.val)

theorem complete {k : ℕ} {m : Book k} {z : ℕ → ℝ} {i : Fin k} {v : ℝ}
    (path : Prefix m z i.val) (cut : (m i).Root (prev i.val z) v) :
    ∃ w, Chain (padded m) w ∧ w i.val = v := by
  let w (j : ℕ) := if j < i.val then z j else if j = i.val then v else 0
  have low (j : ℕ) (hj : j ≤ i.val) : prev j w = prev j z := by
    funext l
    simp [prev,w,l.isLt.trans_le hj]
  have current : w i.val = v := by simp [w]
  refine ⟨w,?_,current⟩
  intro j
  rw [padded,root_union]
  rcases lt_trichotomy j.val i.val with lt|eq|gt
  · left
    rw [low _ lt.le,show w j.val = z j.val by simp [w,lt]]
    exact path j lt
  · have h : j = i := Fin.ext eq
    subst j
    rw [low _ le_rfl,current]
    exact .inl cut
  · exact .inr ⟨0,Nat.zero_lt_one,⟨1,one_ne_zero⟩,by simp [pad,w,gt.not_gt,gt.ne']⟩

variable {X : Type} {s : X → Word} {k : X → ℕ} {m : ∀ x, Book (k x)}

theorem pad_read {r : X → ℕ} (hr : Space s (fun x => ones (r x))) :
    Read s (fun x => pad (r x)) := by
  refine ⟨Short.const _ _,Short.const _ _,?_⟩
  intro Y v x j H g ctx _ hH hg
  exact (digits_space hH hg ((Short.ofUnary hr).lift x ctx)).exactInt

theorem Pages.padded (h : Pages s m) : Pages s (fun x => Menu.padded (m x)) := by
  have both : Space (Polar.request s k) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  exact Read.union h (pad_read both.sndField)

theorem cover (hk : Space s (fun x => ones (k x))) (pos : ∀ x, 0 < k x)
    (hm : Pages s m) :
    ∃ p D, RootList s p D ∧ ∀ x z (i : Fin (k x)), Prefix (m x) z i.val →
      ∀ v, (m x i).Root (prev i.val z) v → (p x).eval v = 0 := by
  obtain ⟨p,D,hp,all⟩ := solve (m:=fun x => padded (m x)) hk pos hm.padded
  refine ⟨p,D,hp,fun x z i path v cut => ?_⟩
  obtain ⟨w,ok,eq⟩ := complete path cut
  rw [← eq]
  exact all x w ok _ i.isLt

#print axioms cover
end
end Bridge.Workspace.Triangular.Menu
