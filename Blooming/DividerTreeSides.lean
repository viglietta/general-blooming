import DividerTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FreeNet.Distributed.DividerTree
noncomputable section
open scoped Classical

variable {q : ℕ} {B : Type} [Fintype B]

def load (mount : B → Support q) (p : Support q) := Fintype.card {b // mount b = p}

theorem load_sum (mount : B → Support q) : ∑ p, load mount p = Fintype.card B := by
  let e : (Σ p, {b // mount b = p}) ≃ B :=
    { toFun := fun x => x.2.val
      invFun := fun b => ⟨mount b,b,rfl⟩
      left_inv := by rintro ⟨_,b,rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e,Fintype.card_sigma]
  rfl

def links (i : Fin q) := if i.val+1 = q then 1 else 2

def free (mount : B → Support q) (d : B → ℕ) : Panel q B → ℕ
  | .inl none => 7
  | .inl (some (side,i)) => load mount (some (side,i)) + links i
  | .inr b => d b - 1

def joined (mount : B → Support q) : Panel q B → ℕ
  | .inl none => load mount none + (if q = 0 then 0 else 2)
  | .inl (some (side,i)) => load mount (some (side,i)) + links i
  | .inr _ => 1

variable (mount : B → Support q) (d : B → ℕ)

abbrev Rim := Σ p, Fin (free mount d p)

def cover : Layout q B (Rim mount d) where
  mount := mount
  owner := Sigma.fst
  bridge := ⟨.inl none,⟨0,by simp [free]⟩⟩
  atHub := rfl
  split := fun _ => false

def sides : (cover mount d).Face → ℕ
  | .inl (_,p) => free mount d p + joined mount p
  | .inr _ => 4

theorem tree : (cover mount d).IsTree := Layout.tree _

theorem side_bound {k m : ℕ} (hh : load mount none = 3)
    (hg : ∀ p, load mount (some p) ≤ k) (hd : ∀ b, d b ≤ m)
    (x : (cover mount d).Face) :
    sides mount d x ≤ max 12 (max (2*k+4) m) := by
  rcases x with ⟨_,(_|b)⟩|_
  · rename_i p
    rcases p with _|⟨s,i⟩
    · simp only [sides,free,joined,hh]
      split <;> omega
    · have := hg (s,i)
      simp only [sides,free,joined,links]
      split <;> omega
  · have := hd b
    simp only [sides,free,joined]
    omega
  · simp only [sides]
    omega

theorem twelve (hh : load mount none = 3)
    (hg : ∀ p, load mount (some p) ≤ 4) (hd : ∀ b, d b ≤ 12)
    (x : (cover mount d).Face) : sides mount d x ≤ 12 :=
  side_bound mount d hh hg hd x

theorem fourteen (hh : load mount none = 3)
    (hg : ∀ p, load mount (some p) ≤ 5) (hd : ∀ b, d b ≤ 14)
    (x : (cover mount d).Face) : sides mount d x ≤ 14 :=
  side_bound mount d hh hg hd x

theorem link_count (hq : 0 < q) : (∑ i : Fin q, links i) + 1 = 2*q := by
  let z : Fin q := ⟨q-1,by omega⟩
  have eq : ∀ i : Fin q, links i + (if i = z then 1 else 0) = 2 := by
    intro i
    simp only [links,Fin.ext_iff,z]
    split <;> split <;> omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  simpa [Finset.sum_add_distrib,Nat.mul_comm] using h

theorem both_count (hq : 0 < q) :
    (∑ p : Bool × Fin q, links p.2) + 2 = 4*q := by
  rw [Fintype.sum_prod_type]
  simp
  have := link_count hq
  omega

theorem rim_count (hq : 0 < q) (hh : load mount none = 3) (hd : ∀ b, 1 ≤ d b) :
    Fintype.card (Rim mount d) = 2 + 4*q + ∑ b, d b := by
  have blades : (∑ b, (d b - 1)) + Fintype.card B = ∑ b, d b := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun b _ => Nat.sub_add_cancel (hd b))
    simpa [Finset.sum_add_distrib] using h
  have groups := load_sum mount
  rw [Fintype.sum_option,hh] at groups
  have links' := both_count hq
  have e : Fintype.card (Rim mount d) = ∑ p, free mount d p := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun p _ => Fintype.card_fin _)
  rw [e,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [free,Prod.mk.eta,Finset.sum_add_distrib]
  omega

theorem total (hq : 0 < q) (hh : load mount none = 3) (hd : ∀ b, 1 ≤ d b) :
    Fintype.card (cover mount d).Face =
      4 + 8*q + 2*Fintype.card B + ∑ b, d b := by
  rw [Layout.face_count,rim_count mount d hq hh hd]
  have none : Fintype.card {t // (cover mount d).split t = true} = 0 := by
    simp [cover]
  rw [none]
  omega

theorem total_bound {m : ℕ} (hq : 0 < q) (hh : load mount none = 3)
    (hd : ∀ b, 1 ≤ d b ∧ d b ≤ m) :
    Fintype.card (cover mount d).Face ≤ 4 + 8*q + (m+2)*Fintype.card B := by
  rw [total mount d hq hh (fun b => (hd b).1),Nat.add_mul]
  have h : ∑ b, d b ≤ m * Fintype.card B := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => (hd b).2)
  omega

#print axioms tree
#print axioms side_bound
#print axioms total
#print axioms total_bound
end
end FreeNet.Distributed.DividerTree
