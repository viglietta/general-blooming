import SolverProjection
import SolverWalkQuery
import SolverLast

namespace Bridge.Workspace.Walk
open Complexity Finset
open Emit (ones)

def kernelMatrix (m rows : ℕ) (A : ℕ → ℕ → ℤ) (i j : ℕ) :=
  let B := gram rows A
  let d := characteristic m B
  projection m B d (lastNZ d (2^m)) (i % 2^m) (j % 2^m)

theorem kernel_columns (m rows : ℕ) (A : ℕ → ℕ → ℤ) (j : ℕ) :
    ∀ i < rows, act m A (fun t => kernelMatrix m rows A t j) i = 0 := by
  let d := characteristic m (gram rows A)
  have h := projection_kernel m rows A d (lastNZ d (2^m))
    (fun i hi k hk => annihilate _ i k m hi hk) (lastNZ_le _ _) (lastNZ_high _ _)
    (j % 2^m) (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro i hi
  apply Eq.trans _ (h i hi)
  unfold act
  apply sum_congr rfl
  intro t ht
  simp only [kernelMatrix,Nat.mod_eq_of_lt (mem_range.mp ht),d]

theorem kernel_nonzero (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hv : ∀ i < rows, act m A v i = 0) (i : ℕ) (hi : i < 2^m) (ne : v i ≠ 0) :
    ∃ j < 2^m, kernelMatrix m rows A i j ≠ 0 := by
  let d := characteristic m (gram rows A)
  have hd : d 0 ≠ 0 := by simp [d]
  obtain ⟨j,hj,h⟩ := projection_nonzero m rows A d (lastNZ d (2^m))
    v hv i hi (lastNZ_ne _ _ hd) ne
  refine ⟨j,hj,?_⟩
  rw [kernelMatrix,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
  exact h

variable {X : Type} {s : X → Word} {m rows : X → ℕ} {A : X → ℕ → ℕ → ℤ}

theorem Entries.gram_matrix (h : Entries s A) (hr : Short s rows) :
    Entries s (fun x => gram (rows x) (A x)) := by
  intro Y u x i j hx hi hj
  have a : IntFamily u (fun y t => A (x y) t (i y) * A (x y) t (j y)) := by
    intro Z w y t hy ht
    exact (h (x ∘ y) (hx.lift y hy) ht (hi.lift y hy)).mul
      (h (x ∘ y) (hx.lift y hy) ht (hj.lift y hy))
  exact a.sum (hr.lift x hx)

theorem Entries.kernel (h : Entries s A) (hm : Space s (fun x => ones (m x)))
    (hr : Short s rows) : Entries s (fun x => kernelMatrix (m x) (rows x) (A x)) := by
  let B := fun x => gram (rows x) (A x)
  let d := fun x => characteristic (m x) (B x)
  have g : Entries s B := h.gram_matrix hr
  have c : IntFamily s d := g.char hm
  have r := c.last (Short.two_pow hm)
  intro Y u x i j hx hi hj
  let R := fun y => lastNZ (d (x y)) (2^m (x y))
  have w : Short u R := r.lift x hx
  let F := fun y l => d (x y) l * pow (m (x y)) (B (x y)) (R y-l)
    (i y % 2^m (x y)) (j y % 2^m (x y))
  have a : IntFamily u F := by
    intro Z v y l hy hl
    have hz := hx.lift y hy
    have G : Entries v (fun z => B (x (y z))) := by
      intro V t z k p hq hk hp
      exact g ((x ∘ y) ∘ z) (hz.lift z hq) hk hp
    have wm := hm.lift (x ∘ y) hz
    have modSize := Short.two_pow wm
    exact (c (x ∘ y) hz hl).mul (G.power wm ((w.lift y hy).sub hl)
      ((hi.lift y hy).rem modSize) ((hj.lift y hy).rem modSize)
      (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)))
  exact a.sum w.succ

#print axioms kernel_nonzero
#print axioms kernel_columns
#print axioms Entries.kernel
end Bridge.Workspace.Walk
