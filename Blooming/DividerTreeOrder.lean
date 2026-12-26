import DividerTreeGroups

namespace FreeNet.Distributed.DividerTree
noncomputable section
open scoped Classical

variable {q r : ℕ} {B H : Type} [Fintype H]

def extremity (r : ℕ) (c : Bool) := if c then r+1 else 0

theorem extremity_inj (r : ℕ) : Function.Injective (extremity r) := by
  rintro (_|_) (_|_) h <;> simp [extremity] at h ⊢

variable (e : Seed q H ↪ B) (t : Spare e ↪ Fin q × Fin r) (hubOrder : H → Bool)

def rank (b : B) : ℕ :=
  match (arrange e).symm b with
  | .inl (.inl h) => extremity r (hubOrder h)
  | .inl (.inr p) => extremity r p.2
  | .inr x => (t x).2.val + 1

theorem rank_hub (h : H) : rank e t hubOrder (e (.inl h)) = extremity r (hubOrder h) := by
  unfold rank
  rw [← arrange_seed e (.inl h),Equiv.symm_apply_apply]

theorem rank_end (i : Fin q) (c : Bool) :
    rank e t hubOrder (e (.inr (i,c))) = extremity r c := by
  unfold rank
  rw [← arrange_seed e (.inr (i,c)),Equiv.symm_apply_apply]

theorem rank_bound (b : B) : rank e t hubOrder b ≤ r+1 := by
  unfold rank
  split
  · unfold extremity; split <;> omega
  · unfold extremity; split <;> omega
  · omega

theorem rank_unique (side : Bool) (hi : Function.Injective hubOrder) {x y : B}
    (group : home e side t x = home e side t y)
    (place : rank e t hubOrder x = rank e t hubOrder y) : x = y := by
  obtain ⟨(a|⟨i,c⟩)|m,rfl⟩ := (arrange e).surjective x <;>
    obtain ⟨(b|⟨j,d⟩)|n,rfl⟩ := (arrange e).surjective y <;>
    simp [home,anchors,rank] at group place ⊢
  · exact hi (extremity_inj r place)
  · exact ⟨group,extremity_inj r place⟩
  · unfold extremity at place
    split at place <;> omega
  · unfold extremity at place
    split at place <;> omega
  · exact t.injective (Prod.ext group (Fin.ext place))

def phase : Support q → ℕ
  | none => 0
  | some (s,i) => 2*i.val + 1 + s.toNat

namespace Assignment
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] {G : Network E V} {j₀ : V} {key : E}
    {P : GuardSlots.Plan G j₀ key q} (D : Assignment P r)

def position : Blades E V → ℕ :=
  Sum.elim (rank _ D.leftMid (fun _ => false)) (rank _ D.rightMid id)

theorem position_bound (b : Blades E V) : D.position b ≤ r+1 := by
  rcases b with l|k
  · exact rank_bound _ D.leftMid (fun _ => false) l
  · exact rank_bound _ D.rightMid id k

theorem left_unique {l k : L (X E V)}
    (same : D.mount (.inl l) = D.mount (.inl k))
    (eq : D.position (.inl l) = D.position (.inl k)) : l = k :=
  rank_unique _ D.leftMid (fun _ => false) false (fun _ _ _ => Subsingleton.elim _ _) same eq

theorem right_unique {l k : R (Y E V)}
    (same : D.mount (.inr l) = D.mount (.inr k))
    (eq : D.position (.inr l) = D.position (.inr k)) : l = k :=
  rank_unique _ D.rightMid id true Function.injective_id same eq

theorem left_rank (i : Fin q) (c : Bool) :
    D.position (.inl (P.left (i,c))) = extremity r c :=
  rank_end _ D.leftMid (fun _ => false) i c

theorem right_rank (i : Fin (q+1)) (c : Bool) :
    D.position (.inr (P.right (i,c))) = extremity r c := by
  induction i using Fin.cases with
  | zero => exact rank_hub _ D.rightMid id c
  | succ j => exact rank_end _ D.rightMid id j c

theorem left_middle (i : Fin q) (l : L (X E V))
    (h : D.mount (.inl l) = some (false,i))
    (other : ∀ c, l ≠ P.left (i,c)) :
    0 < D.position (.inl l) ∧ D.position (.inl l) < r+1 := by
  have ne (c : Bool) : D.position (.inl l) ≠ extremity r c :=
    fun eq => other c (D.left_unique (h.trans (D.left_end i c).symm)
      (eq.trans (D.left_rank i c).symm))
  have a := ne false
  have b := ne true
  have := D.position_bound (.inl l)
  simp only [extremity,Bool.false_eq_true,↓reduceIte] at a b
  omega

theorem right_middle (i : Fin q) (k : R (Y E V))
    (h : D.mount (.inr k) = some (true,i))
    (other : ∀ c, k ≠ P.right (i.succ,c)) :
    0 < D.position (.inr k) ∧ D.position (.inr k) < r+1 := by
  have ne (c : Bool) : D.position (.inr k) ≠ extremity r c :=
    fun eq => other c (D.right_unique (h.trans (D.right_end i c).symm)
      (eq.trans (D.right_rank i.succ c).symm))
  have a := ne false
  have b := ne true
  have := D.position_bound (.inr k)
  simp only [extremity,Bool.false_eq_true,↓reduceIte] at a b
  omega

theorem left_phase (i : Fin q) (c : Bool) :
    phase (D.mount (.inl (P.left (i,c)))) = 2*i.val+1 := by
  rw [D.left_end]
  rfl

theorem right_phase (i : Fin (q+1)) (c : Bool) :
    phase (D.mount (.inr (P.right (i,c)))) = 2*i.val := by
  induction i using Fin.cases with
  | zero => rw [D.right_hub]; rfl
  | succ j => rw [D.right_end]; simp [phase]; omega

theorem guard_order {l k} (h : P.guard l k) :
    ∃ c, D.position (.inl l) = extremity r c ∧ D.position (.inr k) = extremity r c ∧
      (phase (D.mount (.inl l)) = phase (D.mount (.inr k))+1 ∨
       phase (D.mount (.inr k)) = phase (D.mount (.inl l))+1) := by
  obtain ⟨i,c,rfl,h|h⟩ := h <;> subst k <;>
    refine ⟨c,D.left_rank _ _,D.right_rank _ _,?_⟩ <;>
    rw [D.left_phase,D.right_phase] <;> simp
  omega

#print axioms left_unique
#print axioms right_unique
#print axioms guard_order
end Assignment
end
end FreeNet.Distributed.DividerTree
