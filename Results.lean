import WeldComplete
import WeldFaces
import IntegerValidated
import GateGeometry
import LockConclusion
import GateSphereProof
import WeldCellDecision

noncomputable section
namespace GeneralBlooming
open SaddleShell FiniteDrawing Complexity Bridge.TapeSpace
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Gate (Legal Model problem accepted triangular_outputs valid_outputs)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open TriangleTree.Deform (BoundsBall)
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

open SurfaceExact.Polygon

def interior_collision {f : File} (N : SmallLock.Flattening (solid f)) (i j : Fin (embed f).length) :=
  ∃ t ∈ Set.Icc (0:ℝ) 4, ∃ x y,
    Welded.RelativeInterior (polygon (solid f) i) x ∧
    Welded.RelativeInterior (polygon (solid f) j) y ∧ N.send i x t = N.send j y t

private theorem example_statement {f : File} {m : Model} {n a b : ℕ}
    (s : SmallLock.Statement m n a b f) :
    GeometricLegal m f ∧ (∀ i, Convex ℝ (polygon (solid f) i)) ∧
    Nonempty ({p : Point | p.1^2 + p.2.1^2 + p.2.2^2 = 1} ≃ₜ (⋃ i, polygon (solid f) i)) ∧
    f.length = n ∧ (Gate.nodes (solid f)).card = 10 ∧
    (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 3)).card = a ∧
    (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 4)).card = b ∧
    (∀ i j, i ≠ j → ¬PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)) ∧
    (∀ r : ContactPolicy, ¬Nonempty (Motion (solid f) r)) ∧
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ N : SmallLock.Flattening (solid f),
        interior_collision (f:=f) N i j ∨ interior_collision (f:=f) N j k ∨
        interior_collision (f:=f) N i k := by
  obtain ⟨l,nf,count,nt,nq,planes,no,i,j,k,ij,ik,jk,bad⟩ := s
  have g := (legal_iff _ _).mp l
  have h := Welded.valid_of_legal l.general
  refine ⟨g,fun _ => convex_convexHull ℝ _,g.spherical,nf,count,nt,nq,planes,no,
    i,j,k,ij,ik,jk,fun N => ?_⟩
  have collision (a b) (d : N.Collision a b) : interior_collision (f:=f) N a b := by
    obtain ⟨t,ht,x,y,hx,hy,e⟩ := d
    exact ⟨t,ht,x,y,(h.cell_interior hx.mem).mp hx.alone,(h.cell_interior hy.mem).mp hy.alone,e⟩
  exact (bad N).imp (collision _ _) (Or.imp (collision _ _) (collision _ _))

theorem theorem_one :
    (∃ f : List (List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      GeometricLegal .general f ∧ (∀ i, Convex ℝ (polygon (solid f) i)) ∧
      Nonempty ({p : Point | p.1^2 + p.2.1^2 + p.2.2^2 = 1} ≃ₜ (⋃ i, polygon (solid f) i)) ∧
      f.length = 13 ∧ (Gate.nodes (solid f)).card = 10 ∧
      (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 3)).card = 10 ∧
      (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 4)).card = 3 ∧
      (∀ i j, i ≠ j → ¬PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)) ∧
      (∀ r : ContactPolicy, ¬Nonempty (Motion (solid f) r)) ∧
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        ∀ N : SmallLock.Flattening (solid f),
          interior_collision (f:=f) N i j ∨ interior_collision (f:=f) N j k ∨
          interior_collision (f:=f) N i k) ∧
    (∃ f : List (List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      GeometricLegal .triangular f ∧ (∀ i, Convex ℝ (polygon (solid f) i)) ∧
      Nonempty ({p : Point | p.1^2 + p.2.1^2 + p.2.2^2 = 1} ≃ₜ (⋃ i, polygon (solid f) i)) ∧
      f.length = 16 ∧ (Gate.nodes (solid f)).card = 10 ∧
      (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 3)).card = 16 ∧
      (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 4)).card = 0 ∧
      (∀ i j, i ≠ j → ¬PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)) ∧
      (∀ r : ContactPolicy, ¬Nonempty (Motion (solid f) r)) ∧
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        ∀ N : SmallLock.Flattening (solid f),
          interior_collision (f:=f) N i j ∨ interior_collision (f:=f) N j k ∨
          interior_collision (f:=f) N i k) :=
  ⟨⟨SmallLock.Ex13.tab.file,example_statement SmallLock.Ex13.small⟩,
    ⟨SmallLock.Ex16.tab.file,example_statement SmallLock.Ex16.small⟩⟩

def PSPACEComplete (B : Language) : Prop :=
  InPSPACE B ∧ ∀ L, InPSPACE L → PolyRed L B

theorem pspace_complete (r : ContactPolicy) (strict : Bool) :
    PSPACEComplete (Welded.problem r strict) ∧
    PSPACEComplete (problem .general r strict) ∧
    PSPACEComplete (problem .triangular r strict) ∧
    PSPACEComplete (problem .bounded r strict) :=
  ⟨Welded.complete r strict, Gate.pspace_complete .general r strict, Gate.pspace_complete .triangular r strict,
    Gate.pspace_complete .bounded r strict⟩

def polygonal_blooming (r : ContactPolicy) (b : Bool) : Language :=
  fun w => ∃ f : List (List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
    ContinuousBlooming.Drawings.Integer.code f = w ∧ GeometricWelded f ∧
    ∃ M : Motion (solid f) r, Welded.RigidFaces f M.send ∧
      Welded.DisjointInteriors f M.send ∧ (b = true → M.Strict)

def convex_face_blooming (m : Model) (r : ContactPolicy) (b : Bool) : Language :=
  fun w => ∃ f : List (List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
    ContinuousBlooming.Drawings.Integer.code f = w ∧ GeometricLegal m f ∧
    (∀ i, Convex ℝ (polygon (solid f) i)) ∧
    ∃ M : Motion (solid f) r, b = true → M.Strict

theorem geometric_input_test :
    (∀ f, Welded.Valid f ↔ GeometricWelded f) ∧
    (∀ m f, Legal m f ↔ GeometricLegal m f) ∧
    InP (fun w => ∃ f, ContinuousBlooming.Drawings.Integer.code f = w ∧ GeometricWelded f) ∧
    ∀ m, InP (fun w => ∃ f, ContinuousBlooming.Drawings.Integer.code f = w ∧ GeometricLegal m f) := by
  refine ⟨welded_iff,legal_iff,?_,fun m => ?_⟩
  · simp only [← welded_iff]
    exact Welded.recognition
  simp only [← legal_iff]
  exact Gate.recognition m

theorem geometric_languages (r : ContactPolicy) (b : Bool) :
    polygonal_blooming r b = Welded.problem r b ∧
    ∀ m, convex_face_blooming m r b = problem m r b := by
  constructor
  · funext w
    apply propext
    rw [Welded.geometric_language]
    simp only [polygonal_blooming,← welded_iff]
  intro m
  funext w
  apply propext
  have cv (f : File) (i : Fin (embed f).length) :
      Convex ℝ (polygon (solid f) i) := convex_convexHull ℝ _
  simp only [convex_face_blooming,problem,← legal_iff,cv,implies_true,true_and]

theorem polygon_input_verification :
    InP Welded.accepted ∧
    (∀ r b w, (¬ ∃ f, ContinuousBlooming.Drawings.Integer.code f = w) → ¬Welded.problem r b w) ∧
    ∀ r b (f : List (List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)))),
      Welded.problem r b (ContinuousBlooming.Drawings.Integer.code f) ↔
        Welded.Valid f ∧ ∃ M : Motion (solid f) r,
          Welded.FaceConditions (f:=f) M ∧ (b = true → M.Strict) :=
  ⟨Welded.recognition, Welded.rejects_malformed, Welded.face_decision⟩

theorem polygon_reduction (m : Model) (L : Language) (h : InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ f : File,
      u w = ContinuousBlooming.Drawings.Integer.code f ∧
      Legal m f ∧ Welded.Valid f ∧ (∀ i j, ¬Welded.seam f i j) ∧
      BoundsBall (⋃ d, polygon (solid f) d) ∧
      ∀ r b, (L w ↔ Welded.problem r b (u w)) ∧ (L w ↔ problem m r b (u w)) :=
  Welded.common m L h

theorem minimum_degree {f : File} (h : Legal .general f)
    (i : Fin (embed f).length) (p : Point) (a : p ∈ Gate.corners (solid f) i) :
    3 ≤ Gate.degree (solid f) p := by
  have u : i ∉ Gate.star (solid f) i p := fun e => (Finset.mem_filter.mp e).2.1.1 rfl
  have v : insert i (Gate.star (solid f) i p) ⊆
      Finset.univ.filter (fun j => p ∈ Gate.corners (solid f) j) := by
    intro j m
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp m with rfl|c
    · exact a
    exact (Finset.mem_filter.mp c).2.2
  have b := Finset.card_le_card v
  rw [Finset.card_insert_of_notMem u,h.closed.twice i p a] at b
  exact b

theorem restrictions (f : File) :
    (Legal .triangular f ↔ Legal .general f ∧
      ∀ i, (Gate.corners (solid f) i).card = 3) ∧
    (Legal .bounded f ↔ Legal .general f ∧
      ∀ i, (Gate.corners (solid f) i).card ≤ 12 ∧
        ∀ p ∈ Gate.corners (solid f) i,
          Gate.degree (solid f) p ≤ 4) := by
  have rule (m : Model) :
      Legal m f ↔ Legal .general f ∧ ∀ i, Gate.limits m (solid f) i := by
    constructor
    · exact fun h => ⟨h.general,fun i => (h.listed i).2.2.2⟩
    rintro ⟨h,k⟩
    refine ⟨fun i => ?_,h.faces,h.closed,h.links,h.net⟩
    obtain ⟨a,b,c,_⟩ := h.listed i
    exact ⟨a,b,c,k i⟩
  refine ⟨rule .triangular, (rule .bounded).trans ?_⟩
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun i => ⟨(k i).1,fun p hp => ?_⟩⟩
    have r := (k i).2 p hp
    omega
  rintro ⟨h,k⟩
  refine ⟨h,fun i => ⟨(k i).1,fun p hp => ?_⟩⟩
  have r := (k i).2 p hp
  have z := minimum_degree h i p hp
  change Gate.degree (solid f) p = 3 ∨ Gate.degree (solid f) p = 4
  omega

def with_convex_faces (r : ContactPolicy) (b : Bool) (restriction : File → Prop) : Language :=
  fun w => ∃ f : File, ContinuousBlooming.Drawings.Integer.code f = w ∧
    GeometricLegal .general f ∧ restriction f ∧
    (∀ i, Convex ℝ (polygon (solid f) i)) ∧
    ∃ M : Motion (solid f) r, b = true → M.Strict

theorem theorem_two (r : ContactPolicy) (strict : Bool) :
    PSPACEComplete (polygonal_blooming r strict) ∧
    PSPACEComplete (convex_face_blooming .general r strict) ∧
    PSPACEComplete (with_convex_faces r strict (fun f =>
      ∀ i, (Gate.corners (solid f) i).card = 3)) ∧
    PSPACEComplete (with_convex_faces r strict (fun f =>
      ∀ i, (Gate.corners (solid f) i).card ≤ 12 ∧
        ∀ p ∈ Gate.corners (solid f) i, Gate.degree (solid f) p ≤ 4)) := by
  obtain ⟨a,h⟩ := geometric_languages r strict
  have same (m : Model) (R : File → Prop) (e : ∀ f, Legal m f ↔ Legal .general f ∧ R f) :
      with_convex_faces r strict R = problem m r strict := by
    rw [← h]
    funext w
    apply propext
    simp only [with_convex_faces,convex_face_blooming,← legal_iff,e,and_assoc]
  rw [a,h,same .triangular _ (fun f => (restrictions f).1),
    same .bounded _ (fun f => (restrictions f).2)]
  exact pspace_complete r strict

theorem input_verification (m : Model) :
    InP (accepted m) ∧
    (∀ r b w, (¬ ∃ f, ContinuousBlooming.Drawings.Integer.code f = w) → ¬problem m r b w) ∧
    ∀ r b (f : List (List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)))), problem m r b (ContinuousBlooming.Drawings.Integer.code f) ↔
      Legal m f ∧ ∃ M : Motion (solid f) r, b = true → M.Strict :=
  ⟨Gate.recognition m, Gate.rejects_malformed m, Gate.decision m⟩

theorem common_reduction (m : Model) (L : Language) (h : InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ f : File,
      u w = ContinuousBlooming.Drawings.Integer.code f ∧ FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      Legal m f ∧ BoundsBall (⋃ d, polygon (solid f) d) ∧
      ∀ r b, (L w ↔ problem m r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) :=
  valid_outputs m L h

theorem no_blooming :
    ∃ f : File, Legal .triangular f ∧
      (∀ l ∈ f, l.length = 3) ∧
      BoundsBall (⋃ d, polygon (solid f) d) ∧
      (∀ d e, d ≠ e → ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      ∀ r : ContactPolicy, ¬ Nonempty (Motion (solid f) r) := by
  obtain ⟨_,_,k⟩ := triangular_outputs _ (membership .openFaces false)
  obtain ⟨_,f,_,g,t,_,b,n,_,m⟩ := k [true]
  refine ⟨f,g,t,b,n,?_⟩
  rintro r ⟨M⟩
  have h := (m r false).mpr ⟨M,by simp⟩
  exact reject .openFaces false ((syntax_iff _ _ _).mp h).2

end GeneralBlooming
end
