import SolverContactRadiusCatalog
import SolverContactRadiusEndpoints

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {p : X → Poly} {d n : X → ℕ}

theorem RootList.reindex (h : RootList s p d) {a : X → ℝ} (A : LevelCode s a)
    (root : ∀ x, (p x).eval (a x) = 0) :
    Short s (fun x => label (d x) (p x).coeff (Thom.modulus (d x) (p x).coeff) (a x)) := by
  let f (x : X) (u : ℝ) := u = a x
  have check : RootTest s p f := by
    intro Y t x b ctx B _
    exact B.eq (A.lift x ctx)
  let score (x : X) (i : ℕ) : ℤ := if RootList.ok (d x) (p x) (f x) i then 1 else 0
  have fast : IntFamily s score := by
    intro Y u x j ctx hj
    have bit := (h.lift x ctx).check (f:=f ∘ x)
      (by intro Z v y b sub; exact check (x ∘ y) (ctx.lift y sub)) hj
    apply (ExactInt.cond bit (ExactInt.const u 1) (ExactInt.const u 0)).change
    intro y
    simp [score]
  apply (IntFamily.last (d:=score) fast (width_space h.degree)).change
  intro x
  let j := lastNZ (score x) (SignHash.width (d x))
  have hit : RootList.ok (d x) (p x) (f x) j := by
    obtain ⟨k,lk,yes⟩ := (h.valid_iff x (f x)).mpr ⟨_,root x,rfl⟩
    have nz : score x k ≠ 0 := by simp [score,yes]
    by_contra no
    exact lastNZ_exists _ _ ⟨k,lk.le,nz⟩ (ite_eq_right no)
  have eq : rootAt (d x) (p x).coeff j = a x := hit.2
  have lab := (rootAt_spec hit.1).2
  rw [eq] at lab
  exact lab.symm

namespace VectorRead
variable {z : ∀ x, Fin (n x) → ℝ}

def digit {n : ℕ} (d : ℕ) (p : Poly) (z : Fin n → ℝ) (i : ℕ) :=
  if h : i < n then label d p.coeff (Thom.modulus d p.coeff) (z ⟨i,h⟩) else 0

def token {n : ℕ} (d : ℕ) (p : Poly) (z : Fin n → ℝ) :=
  Radix.pack (SignHash.width d) n (digit d p z)

theorem small {n : ℕ} (d : ℕ) (p : Poly) (z : Fin n → ℝ) :
    ∀ i < n, digit d p z i < SignHash.width d := by
  intro i hi
  rw [digit,dite_eq_left hi]
  exact root_label_lt _ _ _

theorem size {n : ℕ} (d : ℕ) (p : Poly) (z : Fin n → ℝ) :
    token d p z < Param.tagBound n d :=
  Radix.pack_lt _ _ _ (Param.width_pos d) (small d p z)

theorem token_read {n d : ℕ} {p : Poly} {z : Fin n → ℝ}
    (nz : p ≠ 0) (dp : natDegree p ≤ d) (root : ∀ i, p.eval (z i) = 0) :
    ContactRadius.Axes.valid d (fun _ : Fin n => p) (token d p z) ∧
      ContactRadius.Axes.point d (fun _ : Fin n => p) (token d p z) = z := by
  have get (i : Fin n) : ContactRadius.Axes.index d (token d p z) i.val =
      label d p.coeff (Thom.modulus d p.coeff) (z i) := by
    rw [ContactRadius.Axes.index,token,Radix.get_pack _ _ _ (Param.width_pos d) (small d p z) _ i.isLt,
      digit,dite_eq_left i.isLt]
  have ok (i) := (hasLabel_iff dp nz (z i)).mp ⟨root i,(get i).symm⟩
  exact ⟨fun i => (ok i).1,funext fun i => (ok i).2.symm⟩

theorem encode (hn : Space s (fun x => ones (n x))) (h : RootList s p d)
    (root : ∀ x i, (p x).eval (z x i) = 0) (read : VectorRead s z) :
    Short s (fun x => token (d x) (p x) (z x)) := by
  apply (width_space h.degree).pack (p:=fun x => digit (d x) (p x) (z x)) hn _
    (fun _ => Param.width_pos _) (fun _ => small _ _ _)
  intro Y t x j ctx hj
  let ok (y : Y) := j y < n (x y)
  let i (y : Subtype ok) : Fin (n (x y.val)) := ⟨j y.val,y.property⟩
  let a (y : Subtype ok) := x y.val
  obtain ⟨A⟩ := read a i (ctx.pull Subtype.val) (hj.pull Subtype.val)
  have val := (h.lift a (ctx.pull Subtype.val)).reindex A (fun y => root _ _)
  exact Short.whenTrue (p:=fun y => j y < n (x y))
    (hj.lt_bit ((Short.ofUnary hn).lift x ctx)) val

theorem decode (h : RootList s p d) (root : ∀ x i, (p x).eval (z x i) = 0)
    (fast : Short s (fun x => token (d x) (p x) (z x))) : VectorRead s z := by
  intro Y t x i ctx hi
  have read := (width_space (h.degree.lift x ctx)).radixGet (fast.lift x ctx) hi
  refine ⟨⟨_,_,_,h.coeff.lift x ctx,h.degree.lift x ctx,read,fun y => h.nz (x y),
    fun y => h.bound (x y),?_⟩⟩
  intro y
  have ok := token_read (h.nz (x y)) (h.bound (x y)) (root (x y))
  apply (hasLabel_iff (h.bound (x y)) (h.nz (x y)) _).mpr
  exact ⟨ok.1 (i y),congrFun ok.2.symm (i y)⟩

#print axioms encode
#print axioms decode
end VectorRead
end
end Bridge.Workspace
