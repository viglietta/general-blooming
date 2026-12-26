import SolverTriangularPlace

namespace Bridge.Workspace.Triangular.BoxCut
open LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open SectionTerms (onVector applyAt placed pair restrict energy)
open BoxSyntax (params vars DataP Spatial base Spec square minus square_eval minus_eval)

def plain (n k : ℕ) := place n k (params n k) 0 (n+2)
def height (n k : ℕ) := applyAt n (params n k) 0

def sideP (n k offset : ℕ) := place n k (params (n+n) (1+k)) offset (n+n+3)
def sideH (n k offset : ℕ) := applyAt n (params (n+n) (1+k)) offset

def double (n k : ℕ) (P t : Term) :=
  pair n (sideP n k 0 P) (sideH n k 0 t) (sideP n k n P) (sideH n k n t)

def delta (n k i : ℕ) :=
  square (minus (.var (slot (params (n+n) (1+k)) i))
    (.var (slot (params (n+n) (1+k)) (n+i))))

def distance (n k : ℕ) := total (delta n k) n

variable {n k : ℕ}
abbrev Setup (n k : ℕ) := DataP (n+n) (1+k)
abbrev Points (n : ℕ) := Spatial (n+n) 0
def level (p : Setup n k) := p ⟨n+n+2,by unfold params; omega⟩

theorem plain_spec (n k : ℕ) (P t : Term) :
    Spec n 0 k (plain n k P) (height n k t)
      (fun p x _ => run n P (tail (n+2) k p) x) (onVector n t) := by
  constructor
  · exact fun p a z b => place_eval (offset:=0) (a:=n+2) (k:=k) p a z b P _ le_rfl (by unfold vars; omega)
      (by intro i; simp [base])
  · exact fun p a z b => placed (offset:=0) p a z b t _ (by unfold vars; omega)
      (by intro i; simp [base])

theorem distance_eval (p : Setup n k) (z : Points n) (a b : ℝ) :
    (distance n k).eval (env p a z b) = pairedCost n (base (n+n) 0 z) := by
  rw [distance,total_eval,← Fin.sum_univ_eq_sum_range,pairedCost,cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin (vars (n+n) 0)) :
      (Term.var (slot (params (n+n) (1+k)) j.val)).eval (env p a z b) = z j := by
    rw [Term.eval,env_space]
  rw [delta,square_eval,minus_eval,h ⟨i.val,by unfold vars; omega⟩,
    h ⟨n+i.val,by unfold vars; omega⟩]
  rfl

theorem restrict_eval (p : Setup n k) (z : Points n) (a b : ℝ) (P t : Term) :
    (restrict n P t).eval (env p a z b) = (P.eval (env p a z b))^2 +
      (t.eval (env p a z b) - level p)^2 := by
  rw [restrict,Term.eval,square_eval,square_eval,minus_eval,Term.eval]
  rw [env_low p a z b ⟨n+n+2,by unfold params; omega⟩]
  rfl

theorem double_spec (n k : ℕ) (P t : Term) :
    Spec (n+n) 0 (1+k) (double n k P t) (distance n k)
      (fun p x _ => energy (run n P (tail (n+n+3) k p)) (onVector n t) (level p) x)
      (pairedCost n) := by
  refine ⟨?_,fun p a z b => distance_eval p z a b⟩
  intro p a z b
  let xy := splitPair n (base (n+n) 0 z)
  have dim : n+n+3+k ≤ params (n+n) (1+k) := by unfold params; omega
  have left : ∀ i : Fin n, z ⟨0+i.val,by unfold vars; omega⟩ = xy.1 i := by
    intro i
    simp [xy,base,splitPair]
  have right : ∀ i : Fin n, z ⟨n+i.val,by unfold vars; omega⟩ = xy.2 i := fun _ => rfl
  rw [double,pair,Term.eval,restrict_eval,restrict_eval]
  simp only [sideP,sideH]
  rw [place_eval (offset:=0) (a:=n+n+3) (k:=k) p a z b P xy.1 dim (by unfold vars; omega) left,
    placed (offset:=0) p a z b t xy.1 (by unfold vars; omega) left,
    place_eval (offset:=n) (a:=n+n+3) (k:=k) p a z b P xy.2 dim (by unfold vars; omega) right,
    placed (offset:=n) p a z b t xy.2 (by unfold vars; omega) right]
  rfl

#print axioms plain_spec
#print axioms double_spec
end Bridge.Workspace.Triangular.BoxCut
