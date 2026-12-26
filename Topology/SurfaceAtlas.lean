import SurfaceMap

noncomputable section
namespace SurfaceExact
open scoped Classical

variable {V F : Type} [Fintype V] [Fintype F]
variable {r : V → V → Prop} {u : F → V → Prop}

namespace PolyMap
variable (h : PolyMap r u)
include h

theorem primal : Connected (ends r) Finset.univ := by
  apply connected_of_walk
  intro x y
  apply Relation.ReflTransGen.mono _ _ _ (h.connected x y)
  intro a b ab
  exact ⟨h.ne ab, edge ab, Finset.mem_univ _, by simp [ends_edge], by simp [ends_edge]⟩

theorem circular_links : Circular (ends r) (sides r u) := by
  intro x f g xf xg
  have l := h.links x f g ((h.incident x f).mp xf) ((h.incident x g).mp xg)
  apply Relation.ReflTransGen.mono _ _ _ l
  rintro a b ⟨y, xy, av, aw, bv, bw⟩
  exact ⟨edge xy, by simp [ends_edge], (sides_edge _ _).mpr ⟨av, aw⟩, (sides_edge _ _).mpr ⟨bv, bw⟩⟩

theorem circular_rims : Circular (sides r u) (ends r) := by
  rintro f x y ⟨e, ef, ex⟩ ⟨d, df, dy⟩
  have l := h.rims f x y ((h.incident x f).mp ⟨e, ex, ef⟩) ((h.incident y f).mp ⟨d, dy, df⟩)
  apply Relation.ReflTransGen.mono _ _ _ l
  rintro a b ⟨ab, av, aw⟩
  exact ⟨edge ab, (sides_edge _ _).mpr ⟨av, aw⟩, by simp [ends_edge], by simp [ends_edge]⟩

theorem face_walk {x : V} {f g : F} (xf : u f x) (xg : u g x) :
    Relation.ReflTransGen (Adj (sides r u) Finset.univ) f g := by
  have p := h.circular_links x f g ((h.incident x f).mpr xf) ((h.incident x g).mpr xg)
  clear xg
  induction p with
  | refl => exact .refl
  | @tail a b _ ab ih =>
    obtain ⟨e, _, ha, hb⟩ := ab
    by_cases eq : a = b
    · exact eq ▸ ih
    exact .tail ih ⟨eq, e, Finset.mem_univ _, ha, hb⟩

theorem dual : Connected (sides r u) Finset.univ := by
  apply connected_of_walk
  intro f g
  obtain ⟨x, fx⟩ := h.everyF f
  obtain ⟨y, gy⟩ := h.everyF g
  induction h.connected x y generalizing g with
  | refl => exact h.face_walk fx gy
  | @tail a b _ ab ih =>
    obtain ⟨m, t, _, both⟩ := h.closed _ _ ab
    have ok := (both m).mpr (.inl rfl)
    exact (ih m ok.1).trans (h.face_walk ok.2 gy)

end PolyMap
end SurfaceExact
end
