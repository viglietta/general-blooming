import SolverSampleWalls

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach
variable {r : ℝ} {m n i u N : ℕ} {P R : V}
    {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n) (T : Space r N)
    (d : Side) (h : i < n) (L : FanSample.Strip u) (ok : ∀ j, Fits (L.profile j))
    (cap : ∀ j, L.station j < N) (len : m+1 = 2*u)

namespace Junction

theorem convex_outside (C : Balance.Chain n) (r : ℝ) (i : ℕ) :
    Convex ℝ {z : SaddleShell.Point | outside C d r i (SaddleKin.point z)} := by
  rintro p ⟨a,b⟩ q ⟨c,e⟩ x y u w eq
  have v := mul_le_mul_of_nonneg_left b u
  have z := mul_le_mul_of_nonneg_left e w
  refine ⟨?_,?_⟩
  · simp only [Front.depth,Q,SaddleKin.point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at a c ⊢
    linarith only [congrArg (x * ·) a,congrArg (y * ·) c,congrArg (· * (1/r^3)) eq]
  cases d <;> simp only [countAt,Balance.Chain.atTime,Side.X,Side.Y,SaddleKin.point,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at v z ⊢ <;>
    linarith only [v,z,congrArg (· * C.line i) eq]

def lineVertices (C : Balance.Chain n) (d : Side) (r : ℝ) : Set SaddleShell.Point :=
  {z | ∃ j ≤ n, z = coords (vertex C d r j)}

variable {F : Type} [Fintype F] (A : Incidence F N)
def deck := convexHull ℝ
  (lineVertices (track G S d) d r ∪ lineVertices (track A T (opposite d)) (opposite d) r)

theorem positive_count (C : Balance.Chain n) : 0 < n := by
  by_contra! e
  have q : n = 0 := by omega
  subst n
  have a := C.ends
  linarith only [a]

include h
theorem inside {q : SaddleShell.Point} (v : q ∈ deck G S T d A) :
    outside (track G S d) d r i (SaddleKin.point q) := by
  suffices sub : deck G S T d A ⊆
      {p | outside (track G S d) d r i (SaddleKin.point p)} from sub v
  refine convexHull_min ?_ (convex_outside d (track G S d) r i)
  rintro _ (⟨j,m,rfl⟩|⟨j,m,rfl⟩)
  · exact own d _ S.toSmall h m
  exact across G S T d h A m (positive_count (track A T (opposite d)))

theorem on_deck (p : Surface (track G S d) d r i P) {x : ℝ}
    (s : -(r^10) ≤ 2*x) (e : x ≤ flat d r i (value (track G S d) r i))
    (q : coords (image G S d i x P) ∈ deck G S T d A) :
    onEdge (track G S d) d r i P ∧ image G S d i x P = P := by
  have k := inside G S T d h A q
  exact support G S d h p s e k.1 k.2

#print axioms on_deck
end Junction

end TriangleTree.FanSample
