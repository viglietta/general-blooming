import IntegerTriangleSurfaces
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open SaddleMount.TrianglePair

variable {k : ℕ} (I : SingleCut.Instance k)

theorem other_wall (p : Changed I) (j : Wall I) (ne : some p.1 ≠ j)
    (t : Fin 2) (r : Bool) : Distant (panel I p) r (patches I (Valence.side I j t)) := by
  apply projected_away I p j ne
  intro x h
  rw [← Valence.rail_projection I j t]
  exact mem_image_of_mem _ h

theorem away_core (p : Changed I) (r : Bool) (t : Rim.Core (Tag I)) :
    Distant (panel I p) r (patches I (.inl t)) := by
  rcases t with (i|j)|i
  · right
    rintro ⟨c,w⟩
    exact Bool.false_ne_true (congrArg Prod.fst w)
  · exact other_wall I p none (by simp) j r
  left
  rintro ⟨c,w⟩
  exact Bool.false_ne_true (congrArg Prod.fst w).symm

theorem away_rim (p : Changed I) (r : Bool) (q : Outer I) (e : switchSide I q = false)
    (t : Fin 2) : Distant (panel I p) r (patches I (Rim.strip q t)) := by
  have n : some p.1 ≠ some q := by
    intro g
    rw [← Option.some.inj g,p.2] at e
    cases e
  have a := other_wall I p (some q) n (Casing.orient (select I q).1 t) r
  rw [Valence.side,Casing.twice] at a
  exact a

theorem splits : Splits (panel I) (collection I) := by
  refine ⟨panel_proper I,separate I,diagonal_faces I,?_⟩
  intro r s h
  rw [all_entries] at h
  obtain ⟨t,rfl⟩ := h
  rcases t with t|⟨q,j⟩
  · left
    obtain ⟨e,w⟩ := fixed I (.inl t) (same_cover I t) r
    dsimp only
    rw [e]
    exact ⟨w,fun p b => away_core I p b t⟩
  cases eq : switchSide I q
  · left
    have a : sewn I (Rim.strip q j) = siteIDs I (Rim.strip q j) := by
      rw [sewn,unchanged I eq]; rfl
    obtain ⟨e,w⟩ := fixed I (Rim.strip q j) a r
    change range (entry I r (Rim.strip q j)) ∈ _ ∧ _
    exact ⟨e.symm ▸ w,fun p b => by
      change Distant _ _ (range (entry I r (Rim.strip q j)))
      rw [e]
      exact away_rim I p b q eq j⟩
  exact .inr ⟨⟨q,eq⟩,_,paired I ⟨q,eq⟩ r j⟩

variable {μ : ℝ} (C : Casing I μ)

def diagonal_data (a : C.Closed) (p : Changed I) :
    Centre (panel I p) C.position false := Classical.choice (diagonals C a p.1)

theorem same_boundary (a : C.Closed) :
    mesh (Repaired.complex I) C.position = C.carrier :=
  ((splits I).surface (diagonal_data I C a)).trans (C.exact_mesh a)

theorem nominal_ball (a : C.Closed) :
    BoundsBall (mesh (Repaired.complex I) C.position) := by
  rw [same_boundary I C a]
  exact C.solid a

theorem nominal_gap (a : C.Closed) {g : ℝ} (hg : 0 < g)
    (d : Gap (Casing.complex I) C.position g) :
    let t := g / (Fintype.card (Site I) * (1 + Fintype.card (Changed I) *
      Flip.bound (diagonal_data I C a)))
    0 < t ∧ Gap (Repaired.complex I) C.position t := by
  let _ : Nonempty (Casing.Site I) := ⟨(false,lowID I)⟩
  exact (splits I).distance (diagonal_data I C a) hg d

theorem nominal (a : C.Closed) : BoundsBall (mesh (Repaired.complex I) C.position) ∧
    ∃ d > 0, Gap (Repaired.complex I) C.position d := by
  obtain ⟨_,hg,d⟩ := C.positive_gap a
  exact ⟨nominal_ball I C a,_,nominal_gap I C a hg d⟩

#print axioms same_boundary
#print axioms nominal_gap
#print axioms nominal
end TriangleTree.Book.Jacket.Repaired
end
