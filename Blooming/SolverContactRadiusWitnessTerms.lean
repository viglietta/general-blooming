import SolverContactRadiusWitness

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus onVector)
open Layout (fst snd slacks early late root objective)
open BoxSyntax (square minus square_eval minus_eval)
open Boundary.Syntax (total total_eval)
open Bridge.Emit (ones)
noncomputable section

def place (n off i : ℕ) : Term := if i < n then .var (off+i) else .const 0
def block (n off : ℕ) (P : Term) := replaceVars (place n off) P

theorem block_eval {n l off : ℕ} (P : Term) (z : Vec l)
    (x : Vec n) (fit : off+n ≤ l) (eq : ∀ i : Fin n, z ⟨off+i.val,by omega⟩ = x i) :
    (block n off P).eval (Formula.extend z) = onVector n P x := by
  rw [block,replaceVars_eval,onVector]
  congr 1
  funext i
  by_cases lt : i < n
  · have e : off+i < l := by omega
    simpa [place,lt,Term.eval,Formula.extend,e] using eq ⟨i,lt⟩
  · simp [place,lt,Term.eval,Formula.extend]

def diff (f g : Term) := square (minus f g)
def meter (n m : ℕ) := square (.var (n+n+m))
def check (d m i : ℕ) :=
  diff (meter d m) ((diff (.var (i+1)) (.var (d+(i+1)))).add (square (.var (d+d+i))))
def side (n off index r : ℕ) :=
  diff ((block n off (radial n)).add (square (.var index))) (.var (n+1+r))

def equation (n m k : ℕ) (P : Term) :=
  let d := len n k
  let A := code n (outer k) P
  (square (block d 0 A)).add ((square (block d d A)).add
    ((side n 1 (d+d+m+1) k).add ((side n (d+1) (d+d+m+2) (thrice k)).add
      ((diff ((meter d m).mul (.var (n+1+twice k))) (.const 1)).add (total (check d m) m)))))

theorem diff_eval (f g : Term) (z : ℕ → ℝ) :
    (diff f g).eval z = (f.eval z - g.eval z)^2 := by
  rw [diff,square_eval,minus_eval]

variable {m n k : ℕ} {P : Term} {le : m ≤ n}
    (p : Data n m k)

theorem var_eval {d : ℕ} (z : Vec d) (i : ℕ) (lt : i < d) :
    (Term.var i).eval (Formula.extend z) = z ⟨i,lt⟩ := by
  simp [Term.eval,Formula.extend,lt]

theorem meter_eval :
    (meter (len n k) m).eval (Formula.extend p) = objective (len n k) m p := by
  rw [meter,square_eval,var_eval p _ (by unfold Layout.dim; omega)]
  rfl

def checkVal (le : m ≤ n) (k : ℕ) (p : Data n m k) (i : Fin m) :=
  let d := len n k
  objective d m p -
    ((eye le k (fst d m p) i - eye le k (snd d m p) i)^2 + (slacks d m p i)^2)

theorem checks_eval (h : m ≤ n) :
    (total (check (len n k) m) m).eval (Formula.extend p) =
      ∑ i : Fin m, checkVal h k p i ^ 2 := by
  rw [total_eval,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ub : n+1 ≤ len n k := by unfold len width; omega
  rw [check,diff_eval,meter_eval,Term.eval,diff_eval,square_eval,
    var_eval p _ (by unfold Layout.dim; omega),var_eval p _ (by unfold Layout.dim; omega),
    var_eval p _ (by unfold Layout.dim; omega)]
  rfl

theorem left_eval (P : Term) :
    (block (len n k) 0 P).eval (Formula.extend p) =
      onVector (len n k) P (fst (len n k) m p) :=
  block_eval P p _ (by unfold Layout.dim; omega) (by intro i; simp [fst])

theorem right_eval (P : Term) :
    (block (len n k) (len n k) P).eval (Formula.extend p) =
      onVector (len n k) P (snd (len n k) m p) :=
  block_eval P p _ (by unfold Layout.dim; omega) (by intro i; rfl)

def read (n m k j : ℕ) (p : Data n m k) := Formula.extend p (n+1+j)

theorem read_eq {j : ℕ} (hj : j ≤ outer k) (hx : fst (len n k) m p ∈ state n (outer k) P) :
    read n m k j p = size j := by
  have s : n+1+j < len n k := by unfold len width; omega
  have t : n+1+j < Layout.dim (len n k) m := by unfold Layout.dim; omega
  simpa [read,Formula.extend,s,t,fst] using ((code_zero _).mp hx).1 j hj

theorem side_left : let d := len n k
    (side n 1 (d+d+m+1) k).eval (Formula.extend p) =
      (penalty 0 (base n (outer k) (fst d m p)) + early d m p ^ 2 - read n m k k p)^2 := by
  dsimp only
  have ub : n+1 ≤ len n k := by unfold len width; omega
  rw [side,diff_eval,Term.eval,Term.eval,square_eval,
    block_eval (off:=1) _ p (base n (outer k) (fst (len n k) m p))
      (by unfold Layout.dim; omega) (by intro i; simp [base,drop,view,fst,add_comm 1 i.val]),
    radial_eq,var_eval p _ (by unfold Layout.dim; omega)]
  rfl

theorem side_right : let d := len n k
    (side n (d+1) (d+d+m+2) (thrice k)).eval (Formula.extend p) =
      (penalty 0 (base n (outer k) (snd d m p)) + late d m p ^ 2 -
        read n m k (thrice k) p)^2 := by
  dsimp only
  have ub : n+1 ≤ len n k := by unfold len width; omega
  rw [side,diff_eval,Term.eval,Term.eval,square_eval,
    block_eval (off:=len n k+1) _ p (base n (outer k) (snd (len n k) m p))
      (by unfold Layout.dim; omega)
      (by intro i; simp [base,drop,view,snd,add_assoc,add_comm 1 i.val]),
    radial_eq,var_eval p _ (by unfold Layout.dim; omega)]
  rfl

#print axioms checks_eval
#print axioms side_left
#print axioms side_right
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
