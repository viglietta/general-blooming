import DividerMotionDrawing

noncomputable section
namespace SaddleShell.DividerMotion.Tree.Bridge
open Set
variable {ι : Type*} {μ t u : ℝ} {T : Tree ι μ t} {i j : ι} (D : T.Bridge)

theorem along_net (h0 : T.Safe 0) (h1 : T.Safe 1)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (h : D.net p = D.net q) (hu : u ∈ Icc (0:ℝ) 4) :
    D.bloom p u = D.bloom q u := by
  have a := (D.net_exact h0 h1 p q).2.1.mp h
  have c := T.contact h0 p q (by simpa only [T.start] using a)
  unfold bloom
  split
  · exact T.opening h0 p q ⟨le_rfl,zero_lt_one⟩ a _
  split
  · exact c _
  exact (D.contact h1 p q (show u-2 ∈ Icc (0:ℝ) 2 from
    ⟨by linarith,by linarith [hu.2]⟩)).mpr (c 1)

theorem outside_middle (h0 : T.Safe 0) (h1 : T.Safe 1)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hu : u ∈ Ioc (0:ℝ) 4) (out : u ∉ Ioo (1:ℝ) 2)
    (h : D.bloom p u = D.bloom q u) : D.net p = D.net q := by
  rw [(D.net_exact h0 h1 p q).2.1]
  unfold bloom at h
  split at h
  · exact T.opening h0 p q ⟨by linarith,by linarith [hu.1]⟩ h 0
  have e : T.carry 1 p = T.carry 1 q := by
    split at h
    · have : u = 2 := by
        have := not_and.mp out (show 1 < u by linarith)
        linarith
      rwa [show u-1 = 1 by linarith] at h
    exact (D.contact h1 p q (show u-2 ∈ Icc (0:ℝ) 2 from
      ⟨by linarith,by linarith [hu.2]⟩)).mp h
  simpa only [T.start] using T.contact h1 p q e 0

end SaddleShell.DividerMotion.Tree.Bridge

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
variable {q : ℕ} {B : Type} {μ t u : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)
  {d e : X.layout.Face} {P Q : Point}

theorem along_net (h0 : T.Safe 0) (h1 : T.Safe 1)
    (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon e)
    (h : X.net d P = X.net e Q) (hu : u ∈ Icc (0:ℝ) 4) :
    X.move d P u = X.move e Q u := by
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  obtain ⟨y,hy,rfl⟩ := (X.unpack e).2.mem.mp hq
  unfold move
  unfold net at h
  rw [Plate.Face.eval_at hx,Plate.Face.eval_at hy] at h ⊢
  exact X.dock.along_net h0 h1 x y h hu

theorem attempt (h0 : T.Safe 0) (h1 : T.Safe 1) :
    ∀ d e, X.layout.Adj d e → ∀ P ∈ X.polygon d, P ∈ X.polygon e →
      ∀ u ∈ Icc (0:ℝ) 4, X.move d P u = X.move e P u := by
  intro d e adj p hp hq u hu
  exact X.along_net h0 h1 hp hq ((X.net_exact h0 h1 hp hq).mpr
    ⟨rfl,.single ⟨adj,(X.contains p d).mp hp,(X.contains p e).mp hq⟩⟩) hu

theorem outside_middle (h0 : T.Safe 0) (h1 : T.Safe 1)
    (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon e)
    (hu : u ∈ Ioc (0:ℝ) 4) (out : u ∉ Ioo (1:ℝ) 2) :
    X.move d P u = X.move e Q u ↔ P = Q ∧ X.labels.linked P d e := by
  rw [← X.net_exact h0 h1 hp hq]
  refine ⟨?_,fun h => X.along_net h0 h1 hp hq h (Ioc_subset_Icc_self hu)⟩
  obtain ⟨x,hx,rfl⟩ := (X.unpack d).2.mem.mp hp
  obtain ⟨y,hy,rfl⟩ := (X.unpack e).2.mem.mp hq
  unfold move net
  rw [Plate.Face.eval_at hx,Plate.Face.eval_at hy,Plate.Face.eval_at hx,Plate.Face.eval_at hy]
  exact X.dock.outside_middle h0 h1 x y hu out

#print axioms attempt
#print axioms outside_middle
end FreeNet.Distributed.DividerTree.Slabs.Actual
