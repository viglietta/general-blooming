import IncidenceRows

namespace SmallLock.Incidence
open ContinuousBlooming.Drawings.Integer
open FiniteDrawing SaddleShell

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {n v t : ℕ}

theorem viaWalk {F : Type} {r s : F → F → Prop} {w : List F}
    (step : ∀ a b, r a b → s a b ∧ s b a) (hw : w.IsChain r)
    {i j : F} (hi : i ∈ w) (hj : j ∈ w) : Relation.ReflTransGen s i j := by
  induction w generalizing i j with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil =>
      obtain rfl := List.mem_singleton.mp hi
      obtain rfl := List.mem_singleton.mp hj
      exact .refl
    | cons b w =>
      obtain ⟨hab, hw'⟩ := List.isChain_cons_cons.mp hw
      obtain ⟨hf, hb⟩ := step _ _ hab
      have hmem : b ∈ b :: w := List.mem_cons_self
      rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hj with rfl | hj'
      · exact .refl
      · exact .head hf (ih hw' hmem hj')
      · exact .tail (ih hw' hi' hmem) hb
      · exact ih hw' hi' hj'

theorem connected {E : Fin n → Fin n → Prop} (p r : Fin n → Fin n) (root : Fin n)
    (down : ∀ i, i = root ∨ E i (p i) ∧ E (p i) i ∧ r (p i) < r i) :
    ∀ i j, Relation.ReflTransGen E i j := by
  have reach : ∀ d : ℕ, ∀ i, (r i).val < d →
      Relation.ReflTransGen E i root ∧ Relation.ReflTransGen E root i := by
    intro d
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      rcases down i with rfl | ⟨h, h', hl⟩
      · exact ⟨.refl, .refl⟩
      obtain ⟨a, b⟩ := ih (p i) (by omega)
      exact ⟨.head h a, .tail b h'⟩
  intro i j
  exact (reach n i (r i).isLt).1.trans (reach n j (r j).isLt).2

theorem backtrack {E : Fin n → Fin n → Prop} (p r : Fin n → Fin n)
    (orient : ∀ i j, E i j → (r i < r j ∧ i = p j) ∨ (r j < r i ∧ j = p i))
    (h : ℕ → Fin n) (hh : ∀ i, E (h i) (h (i+1))) : ∃ i, h i = h (i+2) := by
  have dir := fun i => orient _ _ (hh i)
  have rise : ∃ i, r (h i) < r (h (i+1)) := by
    by_contra hn
    have fall : ∀ i, r (h (i+1)) < r (h i) := by
      intro i
      rcases dir i with a | b
      · exact False.elim (hn ⟨i, a.1⟩)
      · exact b.1
    have bound : ∀ i, (r (h i)).val + i ≤ (r (h 0)).val := by
      intro i
      induction i with
      | zero => exact Nat.le_refl _
      | succ i ih =>
        have := fall i
        omega
    specialize bound n
    omega
  obtain ⟨k, hk⟩ := rise
  by_contra hn
  have rising : ∀ l, r (h (k+l)) < r (h (k+l+1)) := by
    intro l
    induction l with
    | zero => exact hk
    | succ l ih =>
      have hp : h (k+l) = p (h (k+l+1)) := by
        rcases dir (k+l) with a | b
        · exact a.2
        · exact False.elim (lt_asymm ih b.1)
      rcases dir (k+l+1) with a | b
      · exact a.1
      · exact False.elim (hn ⟨k+l, hp.trans b.2.symm⟩)
  have bound : ∀ l, l ≤ (r (h (k+l))).val := by
    intro l
    induction l with
    | zero => exact Nat.zero_le _
    | succ l ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (rising l))
  exact Nat.not_le_of_lt (r (h (k+n))).isLt (bound n)

abbrev Rows (n v t : ℕ) := Fin n → List (Fin v × Fin t)

variable (w : Rows n v t)

def src (i : Fin n) := (w i).toFinset.image Prod.fst
def dst (i : Fin n) := (w i).toFinset.image Prod.snd

abbrev adjacent {u : ℕ} (f : Fin n → Finset (Fin u)) (i j : Fin n) :=
  i ≠ j ∧ 2 ≤ (f i ∩ f j).card

theorem reverse {u : ℕ} {f : Fin n → Finset (Fin u)} {i j : Fin n}
    (h : adjacent f i j) : adjacent f j i :=
  ⟨Ne.symm h.1, by rw [Finset.inter_comm]; exact h.2⟩

abbrev near (x : Fin v) (i j : Fin n) :=
  adjacent (src w) i j ∧ x ∈ src w i ∧ x ∈ src w j

abbrev pin (a : Fin v × Fin t) (i j : Fin n) :=
  adjacent (dst w) i j ∧ a ∈ w i ∧ a ∈ w j

structure Certificate (tri quad : ℕ) (root : Fin n) (parent depth : Fin n → Fin n)
    (around : Fin v → List (Fin n)) (along : Fin t → List (Fin n))
    (base : Fin t → Fin v) : Prop where
  used : (Finset.univ.biUnion (src w)).card = v
  counts : ∀ i, (src w i).card = (w i).length ∧ (dst w i).card = (w i).length
  triangles : (Finset.univ.filter (fun i => (w i).length = 3)).card = tri
  quadrangles : (Finset.univ.filter (fun i => (w i).length = 4)).card = quad
  euler : 2 * (v + n) = (∑ i, (w i).length) + 4
  twice : ∀ i, ∀ x ∈ src w i, (Finset.univ.filter (near w x i)).card = 2
  pairs : ∀ i j, adjacent (src w) i j → ∀ k, adjacent (src w) i k →
    src w i ∩ src w j = src w i ∩ src w k → j = k
  fans : ∀ x, (around x).IsChain (near w x)
  fanCover : ∀ i, ∀ x ∈ src w i, i ∈ around x
  oriented : ∀ i j, adjacent (dst w) i j →
    (depth i < depth j ∧ i = parent j) ∨ (depth j < depth i ∧ j = parent i)
  descent : ∀ i, i = root ∨ adjacent (dst w) i (parent i) ∧ depth (parent i) < depth i
  paths : ∀ y, (along y).IsChain (pin w (base y, y))
  pathCover : ∀ i, ∀ a ∈ w i, a.1 = base a.2 ∧ i ∈ along a.2

end SmallLock.Incidence
