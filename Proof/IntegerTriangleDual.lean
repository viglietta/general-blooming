import IntegerTriangleWeights
noncomputable section
namespace SaddleMount.TrianglePair.Flip

open Set TriangleTree.Deform SaddleShell
open scoped Classical
set_option maxHeartbeats 330000

variable {α β : Type}

abbrev Grid4 (α : Type) := Bool → Bool → α

def half (v : Grid4 α) (r : Bool) (j : Fin 2) : Set α :=
  if j = 0 then {v false r,v false (!r),v true (!r)}
  else {v false r,v true (!r),v true r}

def face4 (v : Grid4 α) := {x | ∃ a b, x = v a b}

def Distant (v : Grid4 α) (r : Bool) (s : Set α) :=
  v false r ∉ s ∨ v true (!r) ∉ s

def Proper (v : Grid4 α) := ∀ b c i j, v b c = v i j → b = i ∧ c = j

def Centre (v : Grid4 α) (p : α → Point) (r : Bool) :=
  Cross (v false r) (v false (!r)) (v true (!r)) (v true r) p

variable {v : Grid4 α} {p : α → Point} {r : Bool} (d : Centre v p r)

theorem half_support (j : Fin 2) : half v r j ⊆ face4 v := by
  intro x h
  unfold half at h
  split at h <;> rcases h with rfl|rfl|rfl
  all_goals first | exact ⟨false,r,rfl⟩ | exact ⟨false,!r,rfl⟩ |
                    exact ⟨true,r,rfl⟩ | exact ⟨true,!r,rfl⟩

theorem opposite (h : Proper v) (j : Fin 2) : Distant v r (half v (!r) j) := by
  unfold half Distant
  rw [Bool.not_not]
  split
  · right
    rintro (z|z|z) <;> have := h _ _ _ _ z <;> cases r <;> simp at this
  left
  rintro (z|z|z) <;> have := h _ _ _ _ z <;> cases r <;> simp at this

theorem Centre.support : d.square.support = face4 v := by
  ext x
  unfold face4
  simp only [Quad.support,Cross.square,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,
    Bool.exists_bool]
  cases r <;> simp only [Bool.not_false,Bool.not_true] <;> tauto

variable [Fintype α] [Fintype β]

theorem Centre.legal (h : Proper v) {R : ℝ} (a : 1/d.s+1/d.t ≤ R) :
    d.square.Legal p R := by
  apply Cross.valid _ a
  all_goals intro e; have := h _ _ _ _ e; cases r <;> simp at this

variable {e : β → Grid4 α} {K : Bool → Set (Set α)}

structure Splits (e : β → Grid4 α) (K : Bool → Set (Set α)) : Prop where
  good : ∀ j, Proper (e j)
  distinct : ∀ i j, i ≠ j → ∀ r, Distant (e i) r (face4 (e j))
  pairs : ∀ i r j, half (e i) r j ∈ K r
  rest : ∀ r s, s ∈ K r →
    (s ∈ K (!r) ∧ ∀ j b, Distant (e j) b s) ∨
    ∃ i j, s = half (e i) r j

def bound (d : ∀ i, Centre (e i) p r) :=
  ∑ i, (1/(d i).s + 1/(d i).t)

omit [Fintype α] in
theorem bound_pos (d : ∀ i, Centre (e i) p r) : 0 ≤ bound d := by
  apply Finset.sum_nonneg
  intro i _
  have := (d i).left
  have := (d i).right
  positivity

theorem Splits.transfer (h : Splits e K) (d : ∀ i, Centre (e i) p r) :
    Transfer (fun i => (d i).square) p (bound d) (K r) (K (!r)) := by
  constructor
  · intro i
    apply Centre.legal _ (h.good i)
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    have := (d j).left
    have := (d j).right
    positivity
  · intro i
    exact ⟨h.pairs i r 0,h.pairs i r 1⟩
  · intro i j ne
    rw [Centre.support]
    exact h.distinct i j ne r
  intro s w
  rcases h.rest (!r) s w with ⟨b,l⟩|⟨i,j,rfl⟩
  · rw [Bool.not_not] at b
    exact .inl ⟨b,fun i => l i r⟩
  right
  refine ⟨i,?_,opposite (h.good i) j⟩
  rw [Centre.support]
  exact half_support _

theorem Splits.surface (h : Splits e K) (d : ∀ i, Centre (e i) p false) :
    mesh (K true) p = mesh (K false) p :=
  Set.Subset.antisymm (h.transfer d).submesh
    (h.transfer (r:=true) (p:=p) (fun i => (d i).reverse)).submesh

theorem Splits.distance [Nonempty α] (h : Splits e K) (d : ∀ i, Centre (e i) p false)
    {g : ℝ} (hg : 0 < g) (gap : Gap (K false) p g) :
    0 < g / (Fintype.card α * (1 + Fintype.card β * bound d)) ∧
    Gap (K true) p (g / (Fintype.card α * (1 + Fintype.card β * bound d))) := by
  have := bound_pos d
  exact ⟨by positivity,(h.transfer d).gap gap hg.le this⟩

#print axioms Splits.distance
#print axioms Splits.surface
end SaddleMount.TrianglePair.Flip
end
