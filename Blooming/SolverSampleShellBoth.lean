import SolverSampleShellExact
import SolverSampleShellSingle

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Gauge
variable {R g x y : ℝ}

open Station Set
variable {U V : Station μ} {n : ℕ}

def Law (U V : Station μ) := Pairing U V ∧ Strong U V ∧ Strong V U

theorem Law.symm (a : Law U V) : Law V U := ⟨a.1.symm,a.2.2,a.2.1⟩

theorem one {C : Profile n μ} {B : Option (Fin (n+1))}
    {l r : Slot (Fin (n+1))} (h : l ≠ r) :
    Strong ⟨_,C,B,l⟩ ⟨_,C,B,r⟩ := by
  intro R s P Q u x y z
  have e := local_force (C:=C) (R:=R) s x y h (τ:=1-u)
    ⟨sub_nonneg.mpr z.2,sub_lt_self _ z.1⟩
  rw [sub_sub_cancel] at e
  have d := e.trans (closer C.E _ _)
  rw [mul_assoc 2,mul_assoc 2] at d
  exact le_of_mul_le_mul_left d (by norm_num : (0:ℝ) < 2)

theorem choices {ι : Type} (C : Profile n μ) (B : Option (Fin (n+1)))
    (m : ι → Fin (n+1)) (g : Function.Injective m) (a : ι → Bool)
    {x y : Option ι}
    (p : Live ⟨_,C,B,x.map fun i => (a i,m i)⟩)
    (q : Live ⟨_,C,B,y.map fun i => (a i,m i)⟩)
    (h : x ≠ y) :
    Law ⟨_,C,B,x.map fun i => (a i,m i)⟩ ⟨_,C,B,y.map fun i => (a i,m i)⟩ := by
  have e : x.map (fun i => (a i,m i)) ≠ y.map (fun i => (a i,m i)) := by
    intro k
    rcases x with _|i <;> rcases y with _|j
    · exact h rfl
    · cases k
    · cases k
    exact h (congrArg some (g (congrArg Prod.snd (Option.some.inj k))))
  exact ⟨local_pair _ _ p q e,one e,one e.symm⟩

theorem linked {i : Fin (U.n+1)} {j : Fin (V.n+1)}
    (p : Live U) (q : Live V)
    (g : Joint U.M.E V.M.E (U.M.K i) (V.M.K j) μ φ b)
    (a : compatible U.M.K μ i b U.tag)
    (d : compatible V.M.K μ j b V.tag) : Law U V :=
  ⟨adjacent p q g a d,facing g a d,facing g.reverse d a⟩

theorem wide {m : ℕ} {A : Mounted n} {C : Mounted m}
    (p : CloseTo U A) (q : CloseTo V C) (z : Mounted.Gap A C μ) : Law U V := by
  refine ⟨away p q z,remote (fun X Y u x y e => z.restrict (p X u x e) (q Y u y e)),remote ?_⟩
  intro Y X u y x e
  rw [dist_comm]
  exact z.restrict (p X u x e) (q Y u y e)

#print axioms linked
#print axioms choices
#print axioms wide
end Gauge
end TriangleTree.Book.Jacket
