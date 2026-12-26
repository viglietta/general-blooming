import GateSurfaceDef
import GateGeoTest
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set
open Triangles (solid)

theorem one_corner {S T V : Set Point} (subs : V.Subsingleton)
    (cov : S ∩ T ⊆ convexHull ℝ V)
    (a : ∀ p ∈ V, IsCorner S p ∧ IsCorner T p)
    (u : ProperFace S (S ∩ T)) (v : ProperFace T (S ∩ T)) : CommonFace S T := by
  refine ⟨u,v,?_⟩
  by_cases h : V.Nonempty
  · obtain ⟨p,hp⟩ := h
    have e : V = {p} := Subset.antisymm (fun q k => subs k hp) (singleton_subset_iff.mpr hp)
    have b : S ∩ T = {p} := by
      rw [e,convexHull_singleton] at cov
      exact Subset.antisymm cov (singleton_subset_iff.mpr ⟨(a _ hp).1.1,(a _ hp).2.1⟩)
    exact Or.inr (Or.inl ⟨p,b,a _ hp⟩)
  rw [not_nonempty_iff_eq_empty.mp h,convexHull_empty] at cov
  exact Or.inl (subset_empty_iff.mp cov)

variable {α : Type} {D : Data α} {i j : α}

theorem corner_set (D : Data α) (i : α) :
    (↑(corners D i) : Set Point) = points D false i := by
  simp [corners,points]

theorem small_joint (n : i ≠ j) :
    ¬ joint D i j ↔ (points D false i ∩ points D false j).Subsingleton := by
  have t : (↑(common D i j) : Set Point) = points D false i ∩ points D false j := by
    rw [common,Finset.coe_inter,corner_set,corner_set]
  rw [←t,←Finset.card_le_one_iff_subsingleton,joint,and_iff_right n]
  omega

theorem folded_cover (e : CommonFace (polygon D i) (polygon D j)) :
    polygon D i ∩ polygon D j ⊆ convexHull ℝ (points D false i ∩ points D false j) := by
  have edge (p : Point) (a : IsCorner (polygon D i) p) (c : IsCorner (polygon D j) p) :
      p ∈ convexHull ℝ (points D false i ∩ points D false j) :=
    subset_convexHull ℝ _ ⟨SparseSides.extremal_mem a,SparseSides.extremal_mem c⟩
  rcases e.2.2 with m|⟨p,m,a,c⟩|⟨p,q,_,m,a,r,c,d,_⟩
  · rw [m];exact empty_subset _
  · rw [m];exact singleton_subset_iff.mpr (edge p a c)
  rw [m]
  rintro _ ⟨t,k,rfl⟩
  exact mix_in (convex_convexHull ℝ _) (edge p a c) (edge q r d) k

def jointCheck (D : Data α) (i j : α) :=
  ProperFace (polygon D i) (polygon D i ∩ polygon D j) ∧
  ProperFace (polygon D j) (polygon D j ∩ polygon D i) ∧
  (PlanarFace (polygon D i ∪ polygon D j) →
    (points D false i ∩ points D false j).Subsingleton) ∧
  (polygon D i ∩ polygon D j ⊆ convexHull ℝ (points D false i ∩ points D false j)) ∧
  sheet D true i ∩ sheet D true j ⊆ convexHull ℝ (points D true i ∩ points D true j)

theorem surface_iff (D : Data α) :
    ((∀ i, localCell D i) ∧ (∀ i j, i ≠ j → jointCheck D i j)) ↔ Surface D := by
  have fin (i : α) : IsCompact (polygon D i) :=
    ((D i).finite_toSet.image Prod.fst).isCompact_convexHull ℝ
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2.1,fun i => (a i).2.2.2,
      ?_,?_,fun i j u => (b i j u).2.2.2.2⟩
    · intro i j u
      obtain ⟨l,r,p,g,_⟩ := b i j u
      rw [inter_comm] at r
      by_cases e : PlanarFace (polygon D i ∪ polygon D j)
      · exact one_corner (p e) g (fun _ h => ⟨(a i).2.2.1 _ h.1,(a j).2.2.1 _ h.2⟩) l r
      exact classify (a i).1 (a j).1 (fin i) (fin j) (fun _ => e) ⟨l,r⟩
    intro i j u e
    exact (small_joint u.1).mpr ((b i j u.1).2.2.1 e) u
  intro g
  refine ⟨fun i => ⟨g.planar i,g.three i,g.extreme i,g.rigid i⟩,?_⟩
  intro i j u
  exact ⟨(g.exactJoint i j u).1,(g.exactJoint j i u.symm).1,
    fun e => (small_joint u).mp fun w => g.nonflat i j w e,
    folded_cover (g.exactJoint i j u),g.developed i j u⟩

theorem Cloud.small {A : X → Set Point} (a : Cloud s A) :
    Can s (fun x => (A x).Subsingleton) := by
  apply Can.change (a.all (fun x p => ∀ q ∈ A x, p = q) ?_)
  · exact fun x => ⟨fun l _ p _ q => l _ p _ q,fun l _ p _ q => l p q⟩
  intro Y t g c p m _
  exact (a.lift c).all (fun y q => p y = q) (fun _ v _ n _ => (m.lift v).equal n)

variable {f : X → File}

theorem row_surface (h : RowFile s f) {i j : ∀ x, Fin (Size (f x))}
    (u : Tally s (fun x => (i x).val)) (v : Tally s (fun x => (j x).val)) :
    Can s (fun x => i x ≠ j x → jointCheck (solid (f x)) (i x) (j x)) := by
  have a := (h.row u).side false
  have b := (h.row v).side false
  have c := (h.row u).side true
  have d := (h.row v).side true
  have e : Can s (fun x => i x = j x) := by
    apply Computes.change (u.asRat.eq v.asRat)
    intro x
    simp [Fin.val_inj]
  have z := (Cloud.plane (a.union b)).change
    (q:=fun x => PlanarFace (polygon (solid (f x)) (i x) ∪ polygon (solid (f x)) (j x)))
    fun _ => (plane_union _ _).symm
  exact e.no.imp ((a.proper b).both ((b.proper a).both ((z.imp (a.inter b).small).both
    ((a.cover b (a.inter b)).both (c.cover d (c.inter d))))))

theorem surface_test (h : RowFile s f) : Can s (fun x => Surface (solid (f x))) := by
  apply Can.change _ (fun x => surface_iff (solid (f x)))
  let r := Computes.num (n:=fun x => Size (f x))
  let p := Computes.extend s r
  have a : RowFile p (fun x => f x.1) := h.weaken r
  have u : Tally p (fun x => x.2.val) := Computes.inner _ _
  refine (Can.indices h.size (fun x i => localCell (solid (f x)) i)
    (row_local (i:=fun x => x.2) a u)).both ?_
  apply Can.indices h.size (fun x i => ∀ j, i ≠ j → jointCheck (solid (f x)) i j)
  let g := Computes.num (n:=fun x : Σ x, Fin (Size (f x)) => Size (f x.1))
  apply Can.indices a.size (fun x j => x.2 ≠ j → jointCheck (solid (f x.1)) x.2 j)
  exact row_surface (s:=Computes.extend p g) (f:=fun x => f x.1.1) (i:=fun x => x.1.2) (j:=fun x => x.2)
    (a.weaken g) (u.weaken g) (Computes.inner _ _)

theorem surface_cost (h : Computes s (fun x => code (f x))) :
    Computes s (fun x => [decide (Surface (solid (f x)))]) :=
  surface_test h

#print axioms surface_cost
end ContinuousBlooming.Drawings.Integer.Gate
end
