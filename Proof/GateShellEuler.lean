import GateShellCount
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {T : Tree (Panel q B) μ t} (X : Actual m T) [Fintype B]
    (D : Data X.layout.Face)

def rims (z : Point) := Finset.univ.filter (fun k : Edges T => z ∈ corners D (X.layout.strip k))

theorem repeated (double : ∀ z ∈ nodes D, (rims X D z).card = 2)
    (four : ∀ k : Edges T, (corners D (X.layout.strip k)).card = 4) :
    (nodes D).card = 2*Fintype.card (Edges T) := by
  have a (k : Edges T) : (nodes D).filter (fun z => z ∈ corners D (X.layout.strip k)) =
      corners D (X.layout.strip k) := by
    ext z
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,h⟩,h⟩⟩
  have z : (nodes D).card * 2 = Fintype.card (Edges T) * 4 := by
    calc
      _ = ∑ z ∈ nodes D, (rims X D z).card := by
        rw [Finset.sum_congr (s₂:=nodes D) (g:=fun _ => 2) rfl double]
        simp
      _ = ∑ k : Edges T, ((nodes D).filter (fun z => z ∈ corners D (X.layout.strip k))).card := by
        simp only [rims,Finset.card_filter]
        rw [Finset.sum_comm]
      _ = _ := by simp only [a,four,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

theorem faceCount : Fintype.card X.layout.Face =
    2 * Fintype.card (Panel q B) + Fintype.card (Edges T) := by
  have h : Fintype.card {x // X.layout.split x = true} = 0 := by simp [Actual.layout]
  rw [X.layout.face_count,h,add_zero]
  congr 2
  simp only [FreeNet.Distributed.DividerTree.Panel,Support,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  omega

theorem total : ∑ i, X.degree i =
    2*(∑ i, ((T.plate i).n+1)) + 4*Fintype.card (Edges T) := by
  have hz : Fintype.card {x // X.layout.split x = true} = 0 := by simp [Actual.layout]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ _ : Bool, ∑ i, ((T.plate i).n + 1)) +
    ((∑ _ : Edges T, (4:ℕ)) + ∑ _ : {x // X.layout.split x = true}, (4:ℕ)) = _
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,hz,Fintype.card_bool]
  omega

variable {A : Blueprint (Panel q B)} (g : A.Good μ η δ)
    (Y : Actual m g.tree) (K : Data Y.layout.Face)

theorem euler (C : A.Complete) (v : ∀ i p, p ∈ corners K i ↔ IsCorner (Y.polygon i) p)
    (double : ∀ z ∈ nodes K, (rims Y K z).card = 2) :
    2 * ((nodes K).card + Fintype.card Y.layout.Face) = (∑ i, (corners K i).card) + 4 := by
  have c (i) : (corners K i).card = Y.degree i := by
    have e : vertices (Y.polygon i) = ↑(corners K i) := Set.ext fun p => (v i p).symm
    rw [←Actual.exact_degree g Y i,e,Set.ncard_coe_finset]
  have u := repeated Y K double (fun k => c (Y.layout.strip k))
  have w := count g C
  rw [u,faceCount,Finset.sum_congr (s₂:=Finset.univ) (g:=Y.degree) rfl (fun i _ => c i),total]
  omega

#print axioms euler
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
