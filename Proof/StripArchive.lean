import StripSwingFile
import DevelopContact
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

structure Archive (T : Tree (Tile J) μ t) where
  X : DividerTree.Slabs.Actual (build J).D.mount T
  physical : T.Physical
  folded : T.Safe 0
  flat : T.Safe 1
  geometry : Valid T.solid T.skin X.polygon
  net : X.StrictDrawing
  correct : ∀ rule, J.canReverse ↔ X.snapshot.data.Blooms rule

namespace Archive
variable (B : Archive T)

def corners : Data B.X.layout.Face := fun d =>
  (B.geometry.polygon d).2.2.2.1.toFinset.image (fun p => (p,B.X.net d p))

theorem corners_le (d : B.X.layout.Face) : (B.corners d).card ≤ 12 := by
  apply Finset.card_image_le.trans
  rw [← Set.ncard_eq_toFinset_card _ (B.geometry.polygon d).2.2.2.1]
  exact B.geometry.sides d

theorem pair {d : B.X.layout.Face} {v : Point × Point} :
    v ∈ B.corners d ↔ v.1 ∈ vertices (B.X.polygon d) ∧ v.2 = B.X.net d v.1 := by
  rcases v with ⟨p,q⟩
  rw [corners,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨by simpa using hx,rfl⟩
  exact fun h => ⟨p,by simpa using h.1,Prod.ext rfl h.2.symm⟩

theorem whole (d : B.X.layout.Face) : polygon B.corners d = B.X.polygon d := by
  have h : Prod.fst '' (↑(B.corners d) : Set (Point × Point)) = vertices (B.X.polygon d) := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (B.pair.mp hv).1
    exact fun hp => ⟨(p,B.X.net d p),B.pair.mpr ⟨hp,rfl⟩,rfl⟩
  rw [polygon,h]
  exact (B.geometry.polygon d).2.2.2.2.symm

variable {r : ContactPolicy} (M : Motion B.corners r)

theorem terminal_map (d : B.X.layout.Face) :
    ∀ p ∈ B.X.polygon d, M.send d p 4 = B.X.net d p := by
  have m : IsRigid (B.X.polygon d) (fun p => M.send d p 4) := by
    intro p hp q hq
    rw [← B.whole] at hp hq
    exact M.rigid d p hp q hq 4 ⟨by norm_num,le_rfl⟩
  have f : IsRigid (B.X.polygon d) (B.X.net d) := fun _ hp _ hq => B.X.net_rigid hp hq
  have endpts : ∀ p ∈ vertices (B.X.polygon d), M.send d p 4 = B.X.net d p :=
    fun p hp => M.finish d (p,B.X.net d p) (B.pair.mpr ⟨hp,rfl⟩)
  have e := (B.geometry.polygon d).2.2.2.2
  rw [e] at m f ⊢
  exact FiniteDrawing.unique m f endpts

def attempt_of_corners : B.X.data.Attempt Twelve.first Twelve.last where
  move d t p := M.send d p t.val
  cont d p hp := (M.continuous d p ((B.whole d).symm ▸ hp)).comp continuous_subtypeVal
  rigid d t p hp q hq :=
    M.rigid d p ((B.whole d).symm ▸ hp) q ((B.whole d).symm ▸ hq) _ t.property
  start d p hp := M.start d p ((B.whole d).symm ▸ hp)
  finish := B.terminal_map M
  keeps := by
    intro d e a p hp hq t
    apply M.retains d e p ((B.whole d).symm ▸ hp) ((B.whole e).symm ▸ hq) _ _ t.property
    rw [B.terminal_map M d _ hp,B.terminal_map M e _ hq]
    exact (B.X.net_exact (B.folded) (B.flat) hp hq).mpr
      ⟨rfl,B.X.kept a hp hq⟩

theorem inside_single {p : Point} {d : B.X.layout.Face}
    (h : p ∈ relativeInterior (B.X.polygon d)) : single B.corners p d := by
  intro e he
  rw [B.whole] at he
  exact (B.X.only B.physical (B.folded) h he).symm

theorem clear_of_corners : (B.attempt_of_corners M).clear := by
  intro t d e ne p hp q hq same
  have a : p ∈ B.X.polygon d := member hp
  have b : q ∈ B.X.polygon e := member hq
  have u := M.safe d e p ((B.whole d).symm ▸ a) q ((B.whole e).symm ▸ b) t.val t.property same
  cases r with
  | openFaces => exact ne (u (B.inside_single hp) (B.inside_single hq))
  | original =>
    have eq : p = q := u
    exact ne (B.X.only B.physical (B.folded) hp (eq.symm ▸ b))

theorem corner_point {d : B.X.layout.Face} {v : Point × Point} (h : v ∈ B.corners d) :
    v.1 ∈ B.X.polygon d := by
  have z := (B.pair.mp h).1
  exact (B.geometry.polygon d).2.2.2.2.symm ▸
    (subset_convexHull ℝ (vertices (B.X.polygon d)) z)


#print axioms clear_of_corners
end Archive
end PairedInteger.Strip.Topology
end
