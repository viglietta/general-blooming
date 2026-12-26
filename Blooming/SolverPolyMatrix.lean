import SolverPolyMatrixRange
import SolverPolyAccess
import SolverRealKernelSpace

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace Bridge.Workspace.Walk Finset
noncomputable section
variable {X : Type} {s : X → Word} {D t u b I J : X → ℕ}
    {p q v : X → ℕ → ℤ} {P Q : X → Poly}

namespace PolyMatrix

theorem conv_entries (hp : IntFamily s p) : Entries s (fun x => conv (p x)) := by
  intro Y r x i j hx hi hj
  apply (ExactInt.cond (hj.le_bit hi) (hp x hx (hi.sub hj)) (ExactInt.const r 0)).change
  intro y
  simp [conv]

theorem matrix_entries (hp : IntFamily s p) (hq : IntFamily s q) (hi : Short s I) :
    Entries s (fun x => matrix (I x) (p x) (q x)) := by
  intro Y r x i j hx ha hb
  have size := hi.lift x hx
  apply (ExactInt.cond (hb.lt_bit size) (conv_entries hp x hx ha hb)
    (conv_entries hq x hx ha (hb.sub size))).change
  intro y
  simp [matrix]

theorem high_entries (hp : IntFamily s p) (hq : IntFamily s q)
    (hi : Short s I) (ht : Short s t) :
    Entries s (fun x => highRows (I x) (t x) (p x) (q x)) := by
  intro Y r x i j hx ha hb
  apply (ExactInt.cond ((ht.lift x hx).lt_bit ha) (matrix_entries hp hq hi x hx ha hb)
    (ExactInt.const r 0)).change
  intro y
  simp [highRows]

theorem right_access (hi : Short s I) (hj : Short s J) (hv : IntFamily s v) :
    PolyAccess s (fun x => rightBlock (I x) (J x) (fun j => (v x j : ℝ))) := by
  refine ⟨fun x j => if j < J x then v x (I x + j) else 0,?_,?_⟩
  · intro Y r x j hx hk
    apply (ExactInt.cond (hk.lt_bit (hj.lift x hx)) (hv x hx ((hi.lift x hx).add hk))
      (ExactInt.const r 0)).change
    intro y
    simp
  · intro x j
    simp [rightBlock,block_coeff]

theorem result_access (hp : IntFamily s p) (hq : IntFamily s q)
    (ep : ∀ x j, (p x j : ℝ) = (P x).coeff j) (eq : ∀ x j, (q x j : ℝ) = (Q x).coeff j)
    (hi : Short s I) (hj : Short s J) (hv : IntFamily s v) :
    PolyAccess s (fun x => result (I x) (J x) (P x) (Q x) (fun j => (v x j : ℝ))) := by
  refine ⟨fun x i => ∑ j ∈ range (I x+J x), matrix (I x) (p x) (q x) i j * v x j,?_,?_⟩
  · intro Y r x i hx ha
    have a : IntFamily r (fun y => matrix (I (x y)) (p (x y)) (q (x y)) (i y)) := by
      intro Z u y j hy hb
      exact matrix_entries hp hq hi (x ∘ y) (hx.lift y hy) (ha.lift y hy) hb
    exact a.dot (IntFamily.lift hv x hx) ((hi.add hj).lift x hx)
  · intro x i
    rw [matrix_eval _ _ _ _ _ _ _ (ep x) (eq x),dotReal,Int.cast_sum]
    exact sum_congr rfl fun j _ => Int.cast_mul _ _

end PolyMatrix
open PolyMatrix

theorem PolyAccess.witness (hp : PolyAccess s P) (hq : PolyAccess s Q)
    (hd : Short s D) (ht : Short s t) (hu : Short s u) (hb : Short s b)
    (dp : ∀ x, natDegree (P x) ≤ D x) (dq : ∀ x, natDegree (Q x) ≤ D x) :
    ∃ S V : X → Poly, PolyAccess s S ∧ PolyAccess s V ∧ ∀ x,
      Admissible (P x) (Q x) (t x) (S x) (V x) ∧ natDegree (S x) ≤ u x ∧
      ((S x).coeff (b x) ≠ 0 ↔ ∃ S' V', Admissible (P x) (Q x) (t x) S' V' ∧
        natDegree S' ≤ u x ∧ S'.coeff (b x) ≠ 0) := by
  let I (x : X) := leftSize (D x) (t x)
  let J (x : X) := natDegree (P x) - t x
  have hi : Short s I := (((Short.const s 2).mul hd).add ht).succ
  have hj : Short s J := (hp.degree hd dp).sub ht
  have bound : Short s (fun x => min (t x) (u x)) :=
    (ht.sub (ht.sub hu)).change fun x => by omega
  obtain ⟨p,ap,ep⟩ := hp
  obtain ⟨q,aq,eq⟩ := hq
  have row : IntFamily s (fun x => matrix (I x) (p x) (q x) (b x)) :=
    fun {_ _} x {_} hx h => matrix_entries ap aq hi x hx (hb.lift x hx) h
  obtain ⟨v,hv,h⟩ := Entries.real_witness
    (A:=fun x => highRows (I x) (min (t x) (u x)) (p x) (q x))
    (B:=fun x => matrix (I x) (p x) (q x) (b x)) (high_entries ap aq hi bound) row (hi.add hd) (hi.add hj)
  refine ⟨_,_,result_access ap aq ep eq hi hj hv,right_access hi hj hv,?_⟩
  intro x
  let y (j : ℕ) := (v x j : ℝ)
  have ok := admissible_of_kernel (u:=u x) (t:=t x) (ep x) (eq x) (dp x) (dq x) y (by
    intro i ri
    have van := (h x).1 i ri
    simpa only [dotReal,y,← Int.cast_mul,← Int.cast_sum,Int.cast_eq_zero] using van)
  refine ⟨ok.1,ok.2,fun ne => ⟨_,_,ok.1,ok.2,ne⟩,?_⟩
  rintro ⟨S,V,good,small,ne⟩
  have possible := kernel_of_admissible (ep x) (eq x) (dp x) (dq x) good small ne
  have nz := (h x).2.mp possible
  rw [matrix_eval _ _ _ _ _ _ _ (ep x) (eq x)]
  simpa only [dotReal,← Int.cast_mul,← Int.cast_sum,ne_eq,Int.cast_eq_zero] using nz

end
#print axioms PolyAccess.witness
end FiniteDrawing.FiniteZero.Thom
