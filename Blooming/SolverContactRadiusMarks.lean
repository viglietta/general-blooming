import SolverContactRadiusPieces

namespace FiniteDrawing.FiniteZero.ContactRadius.Form
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Workspace
open LeanCanny.ETR LeanCanny.Connectivity Set
open FiniteDrawing.Compile.Serial (one_eq two_eq beginNode)
open Signs (tests accepted)
open Shell (Rounded Samples)
noncomputable section

def mark (q : Formula) : Formula := .not (.and q (.not q))
def marked (f a b : Formula) : Formula := .and f (.and (mark a) (mark b))

theorem marked_arity {n : ℕ} {f a b : Formula}
    (hf : f.arity ≤ n) (ha : a.arity ≤ n) (hb : b.arity ≤ n) :
    (marked f a b).arity ≤ n := by
  simp [marked,mark,Formula.arity,hf,ha,hb]

theorem marked_region (n : ℕ) (f a b : Formula) :
    accepted n (marked f a b) = accepted n f := by
  ext z
  simp [accepted,marked,mark,Formula.Holds]

theorem left_test (f a b : Formula) : ∀ t ∈ tests a, t ∈ tests (marked f a b) := by
  intro t ht
  simp [marked,mark,tests,ht]

theorem right_test (f a b : Formula) : ∀ t ∈ tests b, t ∈ tests (marked f a b) := by
  intro t ht
  simp [marked,mark,tests,ht]

def check (n : ℕ) (f q : Formula) (k : ℕ) (z : Nodes n f k) :=
  live n f k z ∧ q.Holds (Formula.extend (point n f k z))

theorem endpoint {n k : ℕ} {f q : Formula} {x : Fin n → ℝ}
    (hf : f.arity ≤ n) (hx : Denotes n q x) (part : ∀ t ∈ tests q, t ∈ tests f)
    (z : Nodes n f k) : x ∈ piece n f k z ↔ check n f q k z := by
  constructor
  · intro hit
    refine ⟨piece_live hf ⟨x,hit⟩,?_⟩
    obtain ⟨w,hw,e⟩ := hit.1
    have truth := Signs.test_congr q (point n f k z) w.1
      (fun t ht => Signs.same_tests hf hw t (part t ht))
    exact truth.mpr ((hx.2 w.1).mpr e)
  · rintro ⟨a,t⟩
    rw [piece_eq hf a,(hx.2 _).mp t]
    exact Signs.self_mem hf x

theorem marked_path {n k : ℕ} {f a b : Formula} {x y : Fin n → ℝ}
    {I J : Type} [Finite I]
    {u : I → Nodes n (marked f a b) k} {p : J → Links n (marked f a b) k}
    (hf : f.arity ≤ n) (hx : Denotes n a x) (hy : Denotes n b y)
    (h : Rounded (inside n (marked f a b)) (poly n (marked f a b)) k)
    (v : Samples (source n (marked f a b) k) u) (w : Samples (links n (marked f a b) k) p) :
    JoinedIn (accepted n f) x y ↔ ∃ i j,
      check n (marked f a b) a k (u i) ∧ check n (marked f a b) b k (u j) ∧
        SingleCut.Reach (graph n (marked f a b) k u p) i j := by
  have ar := marked_arity hf hx.1 hy.1
  rw [← marked_region n f a b,path_iff ar h v w]
  simp only [endpoint ar hx (left_test f a b),endpoint ar hy (right_test f a b)]

variable {X : Type} {s : X → Word} {f a b : X → Formula}

theorem neg_space (ha : Space s (fun x => (a x).toData.toBits)) :
    Space s (fun x => (Formula.not (a x)).toData.toBits) := by
  apply (((Space.poly (const_poly (beginNode 3))).cat ha).cat
    (Space.poly (const_poly [true]))).change
  exact fun x => one_eq 3 (a x).toData

theorem and_space (ha : Space s (fun x => (a x).toData.toBits))
    (hb : Space s (fun x => (b x).toData.toBits)) :
    Space s (fun x => (Formula.and (a x) (b x)).toData.toBits) := by
  apply ((((Space.poly (const_poly (beginNode 4))).cat ha).cat hb).cat
    (Space.poly (const_poly [true]))).change
  exact fun x => two_eq 4 (a x).toData (b x).toData

theorem marked_space (hf : Space s (fun x => (f x).toData.toBits))
    (ha : Space s (fun x => (a x).toData.toBits))
    (hb : Space s (fun x => (b x).toData.toBits)) :
    Space s (fun x => (marked (f x) (a x) (b x)).toData.toBits) :=
  and_space hf (and_space (neg_space (and_space ha (neg_space ha)))
    (neg_space (and_space hb (neg_space hb))))

#print axioms marked_path
#print axioms marked_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Form
