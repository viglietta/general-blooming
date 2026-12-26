import SolverFanMeshMass

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped Classical
variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
    {p : α → Point} {s t : Set α} {i j : α}

theorem Gap.vertex (g : Gap K p d) (pos : 0 < d)
    (a : s ∈ K) (b : t ∈ K) (u : i ∈ s) (v : j ∈ t) (e : p i = p j) : i = j := by
  let w (x y : α) : ℝ := if x = y then 1 else 0
  have m (r : Set α) (k : r ∈ K) (x : α) (h : x ∈ r) : Allowed K (w x) :=
    ⟨fun _ => by unfold w; split <;> simp,r,k,fun y l =>
      ite_eq_right (show x ≠ y by rintro rfl; contradiction)⟩
  have q := g.mass_unique pos (m _ a i u) (m _ b j v)
    (by simp [w,total]) (by simp [w,place,ite_smul,e])
  by_contra h
  have z := congrFun q j
  simp [w,h] at z

#print axioms Gap.vertex
end TriangleTree.Deform
