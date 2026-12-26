import SolverContactRadiusMarks
import SolverContactRadiusWitnessSpace
import SolverContactRadiusWitnessCompact

namespace FiniteDrawing.FiniteZero.ContactRadius.Form
open Complexity Bridge.Workspace LeanCanny.ETR LeanCanny.Connectivity Set
open SectionTerms (locus)
open Bridge.Emit (ones)
open Shell (outer Rounded Samples)
noncomputable section

def vars (n : ℕ) (f : Formula) := Shell.Pair.len (dim n f)
def extraVars (n : ℕ) (f : Formula) (k : ℕ) := Layout.dim (vars n f k) n
def mainTerm (n : ℕ) (f : Formula) (k : ℕ) :=
  Shell.code (dim n f) (outer k) (poly n f)
def linkTerm (n : ℕ) (f : Formula) (k : ℕ) :=
  Shell.Pair.equation (dim n f) n k (poly n f)

theorem main_eq (n : ℕ) (f : Formula) (k : ℕ) :
    locus (vars n f k) (mainTerm n f k) = source n f k := rfl

theorem links_eq (n : ℕ) (f : Formula) (k : ℕ) :
    locus (extraVars n f k) (linkTerm n f k) = links n f k :=
  Set.ext (Shell.Pair.witnesses_iff (inside n f))

theorem main_compact (n : ℕ) (f : Formula) (k : ℕ) :
    IsCompact (locus (vars n f k) (mainTerm n f k)) :=
  Shell.compact_code _ _ _

theorem links_compact (n : ℕ) (f : Formula) (k : ℕ) :
    IsCompact (locus (extraVars n f k) (linkTerm n f k)) :=
  Shell.Pair.compact_witnesses (inside n f) _ _

variable {X : Type} {s : X → Word} {n k : X → ℕ} {f a b : X → Formula}

structure Ready (s : X → Word) (n : X → ℕ) (f : X → Formula) (k : X → ℕ) : Prop where
  count : Space s (fun x => ones (k x))
  mainDim : Space s (fun x => ones (vars (n x) (f x) (k x)))
  linkDim : Space s (fun x => ones (extraVars (n x) (f x) (k x)))
  main : Space s (fun x => (mainTerm (n x) (f x) (k x)).toData.toBits)
  link : Space s (fun x => (linkTerm (n x) (f x) (k x)).toData.toBits)
  ok : ∀ x, Rounded (inside (n x) (f x)) (poly (n x) (f x)) (k x)

theorem ready (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) : ∃ k, Ready s n f k := by
  have hd := dim_space hn hf
  have hp := poly_space hn hf
  obtain ⟨k,hk,ok⟩ := Shell.rounded_space hd hn hp (fun x => inside (n x) (f x))
  have dim := Shell.Pair.len_space hd hk
  exact ⟨k,hk,dim,Layout.dim_space dim hn,Shell.Pair.packet_space hd hk hp,
    Shell.Pair.equation_space hd hn hk hp,ok⟩

theorem ready_marked (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (ha : Space s (fun x => (a x).toData.toBits))
    (hb : Space s (fun x => (b x).toData.toBits)) :
    ∃ k, Ready s n (fun x => marked (f x) (a x) (b x)) k :=
  ready hn (marked_space hf ha hb)

theorem reduction {n k : ℕ} {f a b : Formula} {x y : Fin n → ℝ}
    {I J : Type} [Finite I]
    {u : I → Nodes n (marked f a b) k} {p : J → Links n (marked f a b) k}
    (hf : f.arity ≤ n) (hx : Denotes n a x) (hy : Denotes n b y)
    (h : Rounded (inside n (marked f a b)) (poly n (marked f a b)) k)
    (v : Samples (locus (vars n (marked f a b) k) (mainTerm n (marked f a b) k)) u)
    (w : Samples (locus (extraVars n (marked f a b) k) (linkTerm n (marked f a b) k)) p) :
    JoinedIn (Signs.accepted n f) x y ↔ ∃ i j,
      check n (marked f a b) a k (u i) ∧ check n (marked f a b) b k (u j) ∧
        SingleCut.Reach (graph n (marked f a b) k u p) i j := by
  rw [links_eq] at w
  exact marked_path hf hx hy h v w

#print axioms main_compact
#print axioms links_compact
#print axioms ready_marked
#print axioms reduction
end
end FiniteDrawing.FiniteZero.ContactRadius.Form
