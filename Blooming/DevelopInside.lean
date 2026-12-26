import DevelopContact

noncomputable section
namespace SaddleShell.DividerMotion.Tree.Atlas
open Set
variable {ι β : Type*} {μ t : ℝ} {T : Tree ι μ t} [Fintype β] {H : Ports β} (R : T.Atlas H)

include R in
theorem exposed_in_cell (h : T.Safe 0) {P : Point} {i : ι} (b : P ∈ T.skin)
    (a : P ∈ (T.plate i).volume) : ∃ l : (T.plate i).Face, P ∈ l.polygon := by
  rw [← R.skin_image h] at b
  obtain ⟨x,hx,rfl⟩ := b
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨y,hy,rfl⟩ := (R.bij i).surjOn hp
  have hb : y ∈ H.body := by rw [R.cover]; exact mem_iUnion.mpr ⟨i,hy⟩
  have eq : y = x := R.injective h hb hx.1 ((R.glue_eq h hy).trans e)
  obtain rfl := eq
  obtain ⟨z,hz⟩ := Plate.boundary_mark hp ((R.exterior _ _ hy).mp hx)
  obtain ⟨l,hl⟩ := z.label
  exact ⟨l,l.mem.mpr ⟨z,hl,z.start.trans ((congrArg (T.plate i).physical hz).trans e)⟩⟩

end SaddleShell.DividerMotion.Tree.Atlas

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 800000
variable {q : ℕ} {B β : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) [Fintype β] {H : Ports β}
  (G : T.Physical) (M : T.Matched) (h : T.Safe 0) (R : T.Atlas H)

theorem name_same {i j : Panel q B} {a : (T.plate i).Face} {b : (T.plate j).Face}
    (e : X.name i a = X.name j b) :
    (⟨i,a⟩ : Σ s, (T.plate s).Face) = ⟨j,b⟩ := X.names.injective e

include G M h R in
theorem unique_inside {i : Panel q B} {a : (T.plate i).Face} {P : Point}
    (hp : P ∈ a.polygon) (only : ∀ d, P ∈ X.polygon d → d = X.name i a) :
    P ∈ relativeInterior a.polygon := by
  have exterior : P ∈ T.skin := by
    rw [← X.all_skin]
    exact Set.mem_iUnion.mpr ⟨X.name i a,by rwa [X.polygon_name]⟩
  have one {j : Panel q B} (w : P ∈ (T.plate j).volume) : j = i := by
    obtain ⟨b,hb⟩ := R.exposed_in_cell h exterior w
    have e := only (X.name j b) (by rwa [X.polygon_name])
    exact congrArg Sigma.fst (X.name_same e)
  let S := G.sized i
  rw [Plate.Face.test_relative S a hp]
  intro u ne
  apply lt_of_le_of_ne (((Plate.Face.polygon_system S a P).mp hp).2 u)
  intro hz
  have other (b : (T.plate i).Face) (e : b.slot = u) : False := by
    have hb : P ∈ b.polygon := (Plate.Face.polygon_system S b P).mpr
      ⟨e.symm ▸ hz.symm,((Plate.Face.polygon_system S a P).mp hp).2⟩
    have he := X.name_same (only (X.name i b) (by rwa [X.polygon_name]))
    have id : b = a := eq_of_heq (Sigma.mk.inj he).2
    exact ne (e.symm.trans (congrArg Plate.Face.slot id))
  rcases u with _|(_|k)
  · exact other .front rfl
  · exact other .back rfl
  by_cases pos : 0 < ((T.plate i).K k).shift
  · exact other (.strip k pos) rfl
  obtain ⟨p,mem,rfl⟩ := hp
  have side : OnSide (T.plate i).K k p.1 p.2.1 p.2.2 := by
    refine ⟨Plate.Face.within mem,?_⟩
    exact (test_at (Plate.Face.cellModel (T.plate i) S) (some (some k)) p).symm.trans hz.symm
  rcases M i k pos with ⟨j,e,rfl⟩|⟨j,e,rfl⟩
  · obtain ⟨D⟩ := G.matchSide i j e
    exact Tree.neighbor_ne e (one (D.right_volume side)).symm
  obtain ⟨D⟩ := G.matchSide j i e
  exact Tree.neighbor_ne e (one (D.left_volume side))

end FreeNet.Distributed.DividerTree.Slabs.Actual

namespace FreeNet.Distributed.Twelve.Model
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces FiniteDrawing
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I)

theorem interior_iff {p : Point} {d : B.X.layout.Face} (hp : p ∈ B.X.polygon d) :
    single B.corners p d ↔ p ∈ relativeInterior (B.X.polygon d) := by
  refine ⟨fun h => ?_,B.inside_single⟩
  apply B.X.unique_inside B.g.physical (B.g.matched B.A.complete) (B.g.safe B.folded)
    (B.g.atlas B.folded B.A.complete) (a:=(B.X.unpack d).2) hp
  intro e he
  rw [B.X.name_unpack]
  exact h e (by rwa [B.whole])

theorem open_iff :
    ExplicitFile.feasible B.corners .openFaces false ↔ B.data.Blooms .interior := by
  constructor
  · rintro ⟨M,_⟩
    exact ⟨B.attempt_of_corners M,B.clear_of_corners M⟩
  rintro ⟨A,ok⟩
  refine ⟨B.lift_attempt A .openFaces ?_,by simp⟩
  intro t d e p hp q hq eq
  rw [B.whole] at hp hq
  intro a b
  by_contra ne
  have clear : A.clear := ok
  exact clear t d e ne p ((B.interior_iff hp).mp a) q ((B.interior_iff hq).mp b) eq

def policy (r : ContactPolicy) (s : Bool) : Drawing.Rule :=
  if s then .strict else match r with
  | .original => .original
  | .openFaces => .interior

theorem all_conventions (r : ContactPolicy) (s : Bool) :
    ExplicitFile.feasible B.corners r s ↔ B.staticInput.data.Blooms (policy r s) := by
  apply Iff.trans _ (B.canonical_iff _)
  cases s with
  | true => exact B.strict_iff _
  | false =>
    cases r with
    | original => exact B.original_iff
    | openFaces => exact B.open_iff

#print axioms open_iff
#print axioms all_conventions
#print axioms interior_iff
end FreeNet.Distributed.Twelve.Model
