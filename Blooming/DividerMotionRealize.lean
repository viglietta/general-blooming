import DividerMotionBuild

noncomputable section
namespace SaddleShell.DividerMotion.Blueprint
open Set Real

variable {ι : Type} {μ η δ u : ℝ} (R : Blueprint ι)

structure Safe (η u : ℝ) : Prop where
  active : ∀ i j, R.edge i j → Active (R.joint j).start ((R.joint j).angle u)
  shallow : ∀ i j, R.edge i j → Shallow (R.path i) u
  clear : ∀ i j, i ≠ j → ¬ R.edge i j → ¬ R.edge j i →
    ∀ P ∈ (R.panel i).front, ∀ Q ∈ (R.panel j).front,
    η^2 ≤ sqDist (run 0 false u (R.path i) P) (run 0 false u (R.path j) Q)
  foot : ∀ i, i ≠ R.hub → ∀ P ∈ (R.panel R.hub).foot R.spare,
    ∀ Q ∈ (R.panel i).front, η^2 ≤ sqDist P (run 0 false u (R.path i) Q)

structure Landing (η : ℝ) where
  frame : Point ≃ₜ Point
  rigid : ∀ P Q, sqDist (frame P) (frame Q) = sqDist P Q
  root : ∀ P, frame ((R.panel R.hub).frame.f P) =
    bridgeCoordinates ((R.panel R.hub).side R.spare) P
  far : ∀ i, i ≠ R.hub → ∀ P ∈ (R.panel i).front,
    (frame (run 0 false 1 (R.path i) P)).1 ≤ -η

theorem run_front (t u : ℝ) (L : List Joint) (P : Point) :
    run t false u L P = run 0 false u L P := by
  induction L generalizing P with
  | nil => rfl
  | cons J L ih => rw [run,run,ih];rfl

variable {R} {i j : ι}
namespace Good
variable (g : R.Good μ η δ)

def corners (i : ι) : Corners (g.plate i).K μ :=
  (R.panel i).polygon.namedCorners _ (g.margin i) (R.shift μ i)

def vertex (i : ι) (e : (R.panel i).Edge) (b : Bool) :
    Corner (g.plate i).K μ e ((R.panel i).angle e b) := by
  cases b
  · exact (g.corners i).l e
  · exact (g.corners i).r e

theorem vertex_world (i : ι) (e : (R.panel i).Edge) (b : Bool) :
    EndShift.world (g.plate i).E (g.vertex i e b) (depth μ) 0 =
      (R.panel i).corner e b := by
  cases b <;>
    simp [EndShift.world,EndShift.pos,vertex,Corner.X,Corner.Y,corners,
      SaddlePolygon.Boundary.Outline.namedCorners,SaddlePolygon.Boundary.Outline.relabel,
      SaddlePolygon.Boundary.Outline.corners,Original.corner,plate,
      SaddlePolygon.Boundary.Outline.labels_next]

def ends (i : ι) (e : (R.panel i).Edge) (v : Equiv.Perm Bool) :
    (g.plate i).Ends e where
  i := (R.panel i).angle e (v false)
  j := (R.panel i).angle e (v true)
  a := g.vertex i e (v false)
  b := g.vertex i e (v true)
  ne := ((R.panel i).angle_inj e).ne (v.injective.ne (by decide))

def fit (h : R.edge i j) : (R.joint j).Fit (g.plate i) (g.plate j) where
  parent := (R.pair i j h).i
  child := (R.pair i j h).j
  left P := ((R.pair i j h).left P).trans (R.basis μ i _ P).symm
  right P := by
    change xy ((R.joint j).frame ((R.panel j).frame.f P)) =
      inLeaf _ (sectionAt (R.K μ j _) P).1 P.2.2
    rw [R.basis]
    exact (R.pair i j h).right P
  pShift := by
    change -(R.K μ i _).shift = _
    rw [R.eval,value,R.pHinge]
    exact neg_neg _
  cShift := by
    change -(R.K μ j _).shift = _
    rw [R.eval,value,R.cHinge]
    exact neg_neg _
  pThin := g.small_at _ _ _ (R.pHinge i j h)
  cThin := g.small_at _ _ _ (R.cHinge i j h)

theorem transfer (h : R.edge i j) (b : Bool) :
    (g.fit h).Transfer ((R.pair i j h).near b) ((R.pair i j h).far b) := by
  let F := R.pair i j h
  change (R.K μ j (F.far b)).shift =
    EndShift.adjust (R.K μ j F.j) (R.K μ j (F.far b)) (inset (R.joint j).start _ _)
      (EndShift.run (R.K μ i F.i) (R.K μ i (F.near b)) (inset (R.joint j).start _ _)
        (R.K μ i (F.near b)).shift)
  rw [R.eval,R.eval]
  exact R.propagate h b μ

def seam (h : R.edge i j) : (g.fit h).Seam where
  root := g.ends i (R.pair i j h).i (Equiv.refl _)
  tip := g.ends j (R.pair i j h).j (R.pair i j h).ends
  left := (g.vertex_world _ _ false).trans (((R.pair i j h).matching false).trans
    (g.vertex_world _ _ _).symm)
  right := (g.vertex_world _ _ true).trans (((R.pair i j h).matching true).trans
    (g.vertex_world _ _ _).symm)
  transmitL := g.transfer h false
  transmitR := g.transfer h true

def tree : Tree ι μ (depth μ) where
  plate := g.plate
  hub := R.hub
  noBridge := R.fixed_other
  edge := R.edge
  parent := R.parent
  joint := R.joint
  path := R.path
  root := R.root
  path_eq := R.path_eq
  fit _ _ := g.fit
  η := η
  far := g.far

set_option maxHeartbeats 800000 in
theorem safe (h : R.Safe η u) : g.tree.Safe u where
  active := h.active
  shallow := h.shallow
  clear := by
    intro i j he P hP Q hQ
    change P ∈ (g.plate i).front at hP
    change Q ∈ (g.plate j).front at hQ
    rw [g.front] at hP hQ
    change η^2 ≤ sqDist (run (depth μ) false u (R.path i) P) (run (depth μ) false u (R.path j) Q)
    rw [run_front (depth μ) _ _ P,run_front (depth μ) _ _ Q]
    exact h.clear _ _ he.1 he.2.1 he.2.2 _ hP _ hQ
  foot := by
    intro i hi P hP Q hQ
    change P ∈ (g.plate R.hub).foot at hP
    change Q ∈ (g.plate i).front at hQ
    rw [g.foot] at hP
    rw [g.front] at hQ
    change η^2 ≤ sqDist P (run (depth μ) false u (R.path i) Q)
    rw [run_front]
    exact h.foot _ hi _ hP _ hQ

def bridge (L : R.Landing η) : g.tree.Bridge where
  edge := R.spare
  fixed := R.fixed_hub
  equal k hk := (g.hub_free k hk).trans (g.hub_free _ ((g.positive _ _).mpr R.bridge)).symm
  frame := L.frame
  rigid := L.rigid
  root := L.root
  far := by
    intro i hi P hP
    change P ∈ (g.plate i).front at hP
    rw [g.front] at hP
    rw [Tree.frontAt,run_front]
    exact L.far _ hi _ hP

theorem safe_bloom (L : R.Landing η) (h : ∀ u ∈ UnitRange, R.Safe η u)
    (p : (g.tree.plate i).Mark) (q : (g.tree.plate j).Mark) (hu : u ∈ Icc (0:ℝ) 4)
    (he : (g.bridge L).bloom p u = (g.bridge L).bloom q u) :
    (g.bridge L).bloom p 0 = (g.bridge L).bloom q 0 :=
  (g.bridge L).bloom_safe (fun _ hw => g.safe (h _ hw)) p q hu he
end Good

#print axioms Good.seam
#print axioms Good.tree
#print axioms Good.safe_bloom
end SaddleShell.DividerMotion.Blueprint
