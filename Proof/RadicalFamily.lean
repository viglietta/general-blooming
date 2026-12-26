import RadicalBundle

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

open scoped Classical
variable {J : X → Type} {r : X → ℝ} {a b : ∀ x, J x → ℝ}


structure Family (s : X → Word) where
  core : Field s
  row : {J : X → Type} → (∀ x, J x → ℝ) → Prop
  rat : ∀ {J : X → Type} {u : ∀ x, J x → ℝ} {n : X → ℕ}, Tally s n →
    (∀ x j, Height (n x) (u x j)) → row u
  const : ∀ {J : X → Type} {t}, core.mem t → row (fun x (_ : J x) => t x)
  add : ∀ {J : X → Type} {u v : ∀ x, J x → ℝ}, row u → row v → row (fun x j => u x j + v x j)
  mul : ∀ {J : X → Type} {u v : ∀ x, J x → ℝ}, row u → row v → row (fun x j => u x j * v x j)
  inv : ∀ {J : X → Type} {u : ∀ x, J x → ℝ}, row u → row (fun x j => (u x j)⁻¹)
  cut : ∀ {J : X → Type} (p : ∀ x, J x → Prop) {u v : ∀ x, J x → ℝ},
    row u → row v → row (fun x j => if p x j then u x j else v x j)
  total : ∀ {J : X → Type} [∀ x, Fintype (J x)] {u : ∀ x, J x → ℝ} {n : X → ℕ},
    Tally s n → (∀ x, Fintype.card (J x) ≤ n x) → row u → core.mem (fun x => ∑ j, u x j)

theorem height_sum {ι : Type} (u : ι → ℝ) (t : Finset ι) {k : ℕ}
    (a : ∀ i, Height k (u i)) : Height (t.card*(k+1)) (∑ i ∈ t, u i) := by
  induction t using Finset.induction_on with
  | empty => simpa using Height.zero
  | @insert i t h ih =>
    rw [Finset.card_insert_of_notMem h,Finset.sum_insert h,Nat.succ_mul]
    rw [add_comm (u i)]
    exact (ih.add (a i)).mono (by omega)

def family (s : X → Word) : Family s where
  core := base s
  row := fun {_} u => ∃ n, Tally s n ∧ ∀ x j, Height (n x) (u x j)
  rat := fun h k => ⟨_,h,k⟩
  const := by
    rintro J t ⟨n,h,e⟩
    exact ⟨_,h,fun x _ => e x⟩
  add := by
    rintro J u v ⟨n,h,e⟩ ⟨m,k,d⟩
    exact ⟨_,(h.add k).add (Tally.const s 1),fun x i => (e x i).add (d x i)⟩
  mul := by
    rintro J u v ⟨n,h,e⟩ ⟨m,k,d⟩
    exact ⟨_,h.add k,fun x i => (e x i).mul (d x i)⟩
  inv := by
    rintro J u ⟨n,h,e⟩
    exact ⟨_,h,fun x i => (e x i).inv⟩
  cut := by
    rintro J p u v ⟨n,h,e⟩ ⟨m,k,d⟩
    refine ⟨_,h.add k,fun x i => ?_⟩
    dsimp only
    split
    · exact (e x i).mono (Nat.le_add_right _ _)
    exact (d x i).mono (Nat.le_add_left _ _)
  total := by
    rintro J H u n h l ⟨m,k,e⟩
    exact ⟨_,h.mul (k.add (Tally.const s 1)),fun x =>
      (height_sum (u x) Finset.univ (e x)).mono (Nat.mul_le_mul_right _ (by simpa using l x))⟩

namespace Family
variable (F : Family s)

theorem zero : F.row (fun x (_ : J x) => 0) := F.const F.core.zero

theorem neg (u : F.row a) : F.row (fun x i => -a x i) := by
  simpa only [neg_one_mul] using F.mul (F.const (F.core.neg F.core.one)) u

theorem sub (u : F.row a) (v : F.row b) : F.row (fun x i => a x i - b x i) := by
  simpa only [sub_eq_add_neg] using F.add u (F.neg v)

theorem div (u : F.row a) (v : F.row b) : F.row (fun x i => a x i / b x i) := by
  simpa only [div_eq_mul_inv] using F.mul u (F.inv v)

end Family
#print axioms family
end PairedInteger.Radical
end
