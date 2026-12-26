import GateShellCover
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

variable {T : Tree (Panel q B) μ t} (X : Actual m T)
    {p : Point} {r : Bool} {k l : Edges T}

variable (G : T.Physical) (s : T.Safe 0)
include G in
theorem near (r : Bool) (k : Edges T) :
    touch X.polygon (X.layout.base r k.1) (X.layout.strip k) := by
  rw [touch,X.polygon_base,X.polygon_strip,Plate.strip_line]
  exact long (G.sized _) _ _

include G s in
theorem single {i : Panel q B} {j k : (T.plate i).Edge}
    (n : j ≠ k) (a : p ∈ (T.plate i).line j (level r)) (b : p ∈ (T.plate i).line k (level r))
    (hj : 0 < ((T.plate i).K j).shift) (hk : 0 < ((T.plate i).K k).shift) :
    At X p := by
  let u : Edges T := ⟨i,j,hj⟩
  let v : Edges T := ⟨i,k,hk⟩
  have ne : u ≠ v := by simpa [u,v] using n
  refine ⟨r,u,v,ne,?_,?_,.inl rfl,near X G r u,near X G r v,fun h => (h rfl).elim,?_⟩
  · have eq : X.layout.base r i = X.name i ((T.plate i).base r) := by cases r <;> rfl
    change ∀ d, p ∈ X.polygon d ↔ d = X.layout.base r i ∨ d = X.layout.base r i ∨
      d = X.layout.strip u ∨ d = X.layout.strip v
    rw [eq]
    apply cover_three X G s (b:=.strip j hj) (c:=.strip k hk)
    · rw [← eq]
      exact Sum.inl_ne_inr
    · rw [← eq]
      exact Sum.inl_ne_inr
    · exact fun e => ne (Sum.inr.inj e |> Sum.inl.inj)
    · exact at_base a
    · rw [← Plate.strip_line r j hj] at a
      exact a.2
    rw [← Plate.strip_line r k hk] at b
    exact b.2
  · rw [touch,X.polygon_strip,X.polygon_strip]
    exact combined n a b hj hk
  intro _
  rw [X.polygon_base,X.polygon_strip,X.polygon_strip,Plate.strip_line]
  exact crossing n hk r

end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
