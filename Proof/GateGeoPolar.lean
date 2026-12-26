import GateGeoScan
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set
variable {k : ℕ}

def cone (A : Set (Env k)) (v : Env k) := ∀ a ∈ A, 0 ≤ Compile.dot a v
def ray (u : ℝ) (w : Env k) : Env (k+1) := Fin.cons u w
def down (a : Env (k+1)) : Env k := fun j => a j.succ
def reduce (a b : Env (k+1)) : Env k :=
  fun j => a 0 * (a 0 * b j.succ - a j.succ * b 0)
def recover (a : Env (k+1)) (v : Env k) : Env (k+1) :=
  ray (-(a 0 * Compile.dot (down a) v)) (fun j => (a 0)^2*v j)
def pick (A : Set (Env k)) (p : Env k) := {w ∈ ({p} : Set (Env k)) | cone A w}

def polar : (k : ℕ) → Set (Env k) → Set (Env k)
  | 0,_ => ∅
  | n+1,A =>
      pick A (ray 1 0) ∪ pick A (ray (-1) 0) ∪
      (ray 0 '' polar n (down '' A)) ∪
      ⋃ a ∈ {a ∈ A | a 0 ≠ 0}, recover a '' polar n (reduce a '' A)

theorem polar_finite (A : Set (Env k)) (h : A.Finite) : (polar k A).Finite := by
  induction k with
  | zero => exact finite_empty
  | succ k ih =>
    have p (v : Env (k+1)) : (pick A v).Finite :=
      (finite_singleton v).subset (fun _ t => t.1)
    rw [polar]
    exact (((p _).union (p _)).union ((ih _ (h.image _)).image _)).union
      ((h.subset (show {a ∈ A | a 0 ≠ 0} ⊆ A from fun _ e => e.1)).biUnion fun _ _ => (ih _ (h.image _)).image _)

theorem commute (p q : Env k) : Compile.dot p q = Compile.dot q p := by
  simp [Compile.dot,mul_comm]

theorem rd (q : Env (k+1)) (t : ℝ) (w : Env k) :
    Compile.dot q (ray t w) = q 0*t+Compile.dot (down q) w := dot_cons q t w

theorem inv (a q : Env (k+1)) (w : Env k) :
    Compile.dot q (recover a w) = Compile.dot (reduce a q) w := by
  rw [recover,rd]
  unfold reduce
  rw [dot_update]
  have e : Compile.dot (down q) (fun j => a 0^2*w j) = (a 0)^2*Compile.dot (down q) w := by
    simp [Compile.dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  unfold down
  ring

def fail (A : Set (Env k)) (q : Env k) := ∃ w, cone A w ∧ Compile.dot q w < 0

theorem range_fail {n : ℕ} (A : Fin n → Env k) (q : Env k) :
    fail (Set.range A) q ↔ hasSep A q := by simp [fail,cone,hasSep]

theorem branches (A : Set (Env (k+1))) (h : A.Finite) (q : Env (k+1)) :
    fail A q ↔ ((∀ i ∈ A, 0 ≤ i 0) ∧ q 0 < 0) ∨ ((∀ i ∈ A, i 0 ≤ 0) ∧ 0 < q 0) ∨
    fail (down '' A) (down q) ∨ ∃ a ∈ A, a 0 ≠ 0 ∧ fail (reduce a '' A) (reduce a q) := by
  let inst := h.fintype
  let e := (Fintype.equivFin A).symm
  let a := fun i => (e i).val
  have E : Set.range a = A := by
    ext v
    exact ⟨fun ⟨i,b⟩ => b ▸ (e i).property,fun w => ⟨e.symm ⟨v,w⟩,by simp [a]⟩⟩
  rw [← E,range_fail,decompose]
  simp only [← Set.range_comp,Set.forall_mem_range,Set.exists_range_iff,range_fail]
  rfl

theorem exists_ray (A : Set (Env k)) (h : A.Finite) (q : Env k) :
    fail A q ↔ ∃ w ∈ polar k A, Compile.dot q w < 0 := by
  induction k with
  | zero => simp [fail,Compile.dot,polar]
  | succ k ih =>
    rw [branches A h q,polar]
    have z : ∀ p : Env k, Compile.dot p 0 = 0 := fun _ => by simp [Compile.dot]
    have p (u : ℝ) : (∃ w ∈ pick A (ray u 0), Compile.dot q w < 0) ↔
        (∀ a ∈ A, 0 ≤ a 0*u) ∧ q 0*u < 0 := by
      simp [pick,cone,and_assoc,rd,z]
    have y (f : Env (k+1) → Env k) (b : Env k) := ih _ (h.image f) b
    simp only [exists_mem_union,p,exists_mem_image,Set.exists_mem_iUnion,
      Set.mem_ofPred_eq,inv,y,rd,mul_zero,mul_one,mul_neg,zero_add,neg_lt_zero,neg_nonneg]
    simp only [exists_prop,and_assoc,or_assoc]

theorem polar_spec (A : Set (Env k)) (h : A.Finite) (q : Env k) :
    cone (polar k A) q ↔ ∀ w, cone A w → 0 ≤ Compile.dot q w := by
  rw [← not_iff_not]
  simpa only [cone,not_forall,not_le,exists_prop,commute _ q,fail] using (exists_ray A h q).symm

#print axioms polar_spec
end ContinuousBlooming.Drawings.Integer.Gate
end
