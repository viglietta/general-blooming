import SolverTriangularBook
import SolverVectorRead

namespace Bridge.Workspace.Triangular.Menu
open Complexity ConvexUnfolding Rewrite Finset FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k : X → ℕ} {m : ∀ x, Book (k x)}

def Pages (s : X → Word) (m : ∀ x, Book (k x)) : Prop :=
  Read (r:=fun a : (x : X) × Fin (k x) => a.2.val) (Polar.request s k) (fun a => m a.1 a.2)

theorem solve (hk : Space s (fun x => ones (k x))) (pos : ∀ x, 0 < k x)
    (hm : Pages s m) :
    ∃ p D, RootList s p D ∧ ∀ x z, Chain (m x) z → ∀ i < k x, (p x).eval (z i) = 0 := by
  unfold Pages at hm
  obtain ⟨R,hR,bd⟩ := VectorRead.uniform hk (hm.count.add hm.degree)
  have size (x i) : (m x i).count ≤ R x := (Nat.le_add_right _ _).trans (bd x i)
  have deg (x i) : (m x i).deg ≤ R x := (Nat.le_add_left _ _).trans (bd x i)
  let file := Countdown.code s
  let F (x : X × Word) := select (m x.1) (R x.1) (Controller.value x.2)
  let A (x : X × Word) := fetch (m x.1) (pos x.1) (R x.1) (Controller.value x.2)
  have ctx := Countdown.first s
  have idx := Short.ofWord (Countdown.second s)
  have data : Walk.Entries file A := by
    intro Y u x i t hx hi ht
    have h := ctx.lift x hx
    have n := hk.lift (Prod.fst ∘ x) h
    let a (y : Y) : (q : X) × Fin (k q) :=
      ⟨(x y).1,⟨i y % k (x y).1,Nat.mod_lt _ (pos _)⟩⟩
    have code : Space u (fun y => Polar.request s k (a y)) :=
      h.pair (Space.onesOfShort (hi.rem (Short.ofUnary n)) n
        (fun y => (Nat.mod_lt _ (pos (x y).1)).le))
    have r := hR.lift (Prod.fst ∘ x) h
    exact hm.sample a code (digits_space r (idx.lift x hx) hi) r.succ ht
  obtain ⟨p,hp,spec⟩ := Fixed.grid_all (F:=F) (A:=A) (hk.lift Prod.fst ctx)
    (hR.succ.lift Prod.fst ctx) data (fun x => tested (pos x.1) (deg x.1) _)
    (fun x => pos x.1) (fun _ => Nat.succ_pos _)
  have count := hR.succ.radixPow hk
  obtain ⟨w,hw,room⟩ := count.indexWidth
  let arg (x : X) (j : ℕ) := (x,counter (w x) j)
  let Q (x : X) (j : ℕ) := p (arg x j)
  have fam : PolyFamily s Q := by
    intro Y u x j hx hj
    exact hp.coeff.lift (fun y => arg (x y) (j y)) (hx.pair (hj.field (hw.lift x hx)))
  have total : Short s (fun x => Fixed.total (k x) (R x+1)) :=
    (Short.ofUnary hk).mul (Fixed.degree_access hk hR.succ)
  refine ⟨_,_,⟨fam.prod count,count.mul total,?_,?_⟩,?_⟩
  · intro x
    exact prod_induction _ (fun q => q ≠ (0 : Poly)) (fun _ _ => product_ne)
      one_ne_zero (fun j _ => hp.nz (arg x j))
  · intro x
    exact prod_degree (Q x) _ _ (fun j _ => hp.bound (arg x j))
  · intro x z hz i hi
    obtain ⟨j,hj,ok⟩ := encode (size x) hz
    rw [Polynomial.eval_prod]
    apply prod_eq_zero (mem_range.mpr hj)
    apply spec (arg x j) z _ i hi
    have eq : Controller.value (arg x j).2 = j := counter_value (hj.trans (room x))
    unfold F
    rw [eq]
    exact ok

#print axioms solve
end
end Bridge.Workspace.Triangular.Menu
