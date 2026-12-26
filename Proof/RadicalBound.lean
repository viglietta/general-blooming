import GridComplete
import GridFloor

noncomputable section
namespace PairedInteger.Radical
open Complexity ConvexUnfolding FreeNet.BitGrid
open scoped Classical

variable {X : Type} {s : X → Word} {f g : X → ℝ}

def Bounded (s : X → Word) (f : X → ℝ) :=
  ∃ n : X → ℕ, Tally s n ∧ ∀ i, |f i| ≤ 2^(n i)

def Rational (s : X → Word) (f : X → ℝ) :=
  ∃ n : X → ℕ, Tally s n ∧ ∀ i, Height (n i) (f i)

theorem Bounded.add (u : Bounded s f) (v : Bounded s g) : Bounded s (fun i => f i + g i) := by
  obtain ⟨n,h,a⟩ := u
  obtain ⟨m,k,b⟩ := v
  refine ⟨_,(h.add k).add (Tally.const s 1),fun i => ?_⟩
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right (n i) (m i))
  have v := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left (m i) (n i))
  rw [pow_succ]
  linarith only [abs_add_le (f i) (g i),a i,b i,u,v]

theorem Bounded.mul (u : Bounded s f) (v : Bounded s g) : Bounded s (fun i => f i * g i) := by
  obtain ⟨n,h,a⟩ := u
  obtain ⟨m,k,b⟩ := v
  refine ⟨_,h.add k,fun i => ?_⟩
  rw [pow_add,abs_mul]
  exact mul_le_mul (a i) (b i) (abs_nonneg _) (by positivity)

theorem Bounded.root (u : Bounded s f) : Bounded s (fun i => Real.sqrt (f i)) := by
  obtain ⟨n,h,a⟩ := u
  refine ⟨n,h,fun i => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  have p := one_le_pow₀ (n:=n i) (show (1:ℝ) ≤ 2 by norm_num)
  exact ⟨by positivity,(le_abs_self _).trans ((a i).trans (by nlinarith only [p]))⟩

structure Field (s : X → Word) where
  mem : (X → ℝ) → Prop
  rational : ∀ {u}, Rational s u → mem u
  bound : ∀ {u}, mem u → Bounded s u
  add : ∀ {u v}, mem u → mem v → mem (fun i => u i + v i)
  mul : ∀ {u v}, mem u → mem v → mem (fun i => u i * v i)
  inv : ∀ {u}, mem u → mem (fun i => (u i)⁻¹)
  cut : ∀ (P : X → Prop) {u v}, mem u → mem v → mem (fun i => if P i then u i else v i)

def base (s : X → Word) : Field s where
  mem := Rational s
  rational := id
  bound := fun ⟨n,k,e⟩ => ⟨n,k,fun i => abs_height (e i)⟩
  add := by
    rintro f g ⟨n,h,a⟩ ⟨m,k,b⟩
    exact ⟨_,(h.add k).add (Tally.const s 1),fun i => (a i).add (b i)⟩
  mul := by
    rintro f g ⟨n,h,a⟩ ⟨m,k,b⟩
    exact ⟨_,h.add k,fun i => (a i).mul (b i)⟩
  inv := by
    rintro f ⟨n,h,a⟩
    exact ⟨n,h,fun i => (a i).inv⟩
  cut := by
    rintro P f g ⟨n,h,a⟩ ⟨m,k,b⟩
    refine ⟨_,h.add k,fun i => ?_⟩
    dsimp only
    split
    · exact (a i).mono (Nat.le_add_right _ _)
    exact (b i).mono (Nat.le_add_left _ _)

namespace Field
variable (F : Field s)
theorem zero : F.mem (fun _ => 0) := F.rational ⟨_,Tally.const s 0,fun _ => Height.zero⟩
theorem one : F.mem (fun _ => 1) := F.rational ⟨_,Tally.const s 0,fun _ => Height.one⟩
theorem neg (a : F.mem f) : F.mem (fun i => -f i) := by
  have h : F.mem (fun _ => -1) := F.rational ⟨_,Tally.const s 0,fun _ => Height.one.neg⟩
  simpa only [neg_one_mul] using F.mul h a

theorem sub (a : F.mem f) (b : F.mem g) : F.mem (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using F.add a (F.neg b)

theorem extend (a : F.mem f) (eq : ∀ i, f i = g i) : F.mem g := (funext eq) ▸ a

end Field
#print axioms base
end PairedInteger.Radical
end
