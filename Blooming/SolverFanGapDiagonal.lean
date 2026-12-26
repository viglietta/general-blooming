import SolverFanGapFacet

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest)
open Casing (depth endpoint node pairIDs)
open Fill (Mesh index)
open TriangleTree.Blade.Joint (Corner)
variable {n : ℕ} {μ : ℝ} {ι : Type}
    {M : Profile n μ} {x : Point} {S T : Set (Pin n)}
    {b : Bool} {i j : Fin (n+1)}

def half (i : Fin (n+1)) (k : Fin 2) : Set (Pin n) := range (pairIDs (endpoint i) k)

theorem half0 (i : Fin (n+1)) : half i 0 = {(false,i),(false,i+1),(true,i+1)} :=
  Casing.pair_range _ _ false 0

theorem half1 (i : Fin (n+1)) : half i 1 = {(false,i),(true,i+1),(true,i)} :=
  Casing.pair_range _ _ false 1

theorem half_on {k : Fin 2} (m : S ⊆ half i k) : Wall i S := by
  intro w h
  obtain ⟨c,e⟩ := m h
  subst w
  fin_cases k <;> cases c <;> first | exact .inl rfl | exact .inr rfl

theorem same_tri (a : Packet (point M) x S) (c : Packet (point M) x T)
    (f : Corner → Pin n) (l : S ⊆ range f) (r : T ⊆ range f) : Share S T := by
  have w : range f ⊆ {f .apex,f .lo,f .hi} := by
    rintro _ ⟨(_|_|_),rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  exact a.three c (exposed M) _ _ _ (l.trans w) (r.trans w)

namespace Diagonal

def value (M : Profile n μ) (i : Fin (n+1)) (P : Point) :=
  slack M (M.A.left i) P - Block.span M i 1 * P.2.2

theorem linear (M : Profile n μ) (i : Fin (n+1)) : LinearTest (value M i) := by
  intro a b e P Q
  unfold value
  rw [slack_test M _ a b e]
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  ring

theorem first (M : Profile n μ) (i : Fin (n+1)) (b : Bool) :
    value M i (point M (b,i)) = -Block.span M i 1 * depth b := by
  have p := (slack_zero M (M.A.left i) (b,i)).mpr
    (.inr (by rw [M.left,sub_add_cancel]))
  rw [value,p,zero_sub,neg_mul]
  rfl

theorem second (M : Profile n μ) (i : Fin (n+1)) (b : Bool) :
    value M i (point M (b,i+1)) =
      Block.span M i (depth b) - Block.span M i 1 * depth b := by
  have p := congrArg Prod.fst (Block.projected M i 1 (between b))
  change slack M (M.A.left i) (M.A.edge i 1 (depth b)) = 1*Block.span M i (depth b) at p
  rw [one_mul] at p
  rw [value,point,Block.at_end M (between b)]
  exact congrArg (· - Block.span M i 1 * depth b) p

theorem start (M : Profile n μ) (i : Fin (n+1)) : value M i (point M (false,i)) = 0 := by
  rw [first,show depth false = 0 from rfl,mul_zero]

theorem stop (M : Profile n μ) (i : Fin (n+1)) : value M i (point M (true,i+1)) = 0 := by
  rw [second,show depth true = 1 from rfl,mul_one,sub_self]

theorem positive (M : Profile n μ) (i : Fin (n+1)) : 0 < value M i (point M (false,i+1)) := by
  rw [second,show depth false = 0 from rfl,mul_zero,sub_zero]
  exact Block.span_pos M i (between false)

theorem negative (M : Profile n μ) (i : Fin (n+1)) : value M i (point M (true,i)) < 0 := by
  rw [first,show depth true = 1 from rfl,mul_one,neg_lt_zero]
  exact Block.span_pos M i (between true)

#print axioms second
end Diagonal
end Quilt
end TriangleTree.Book.Jacket
