import GateTriBalance

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Jacket TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth TriangleTree.Growth.Cover TriangleTree.Growth.Valence
open Set Relation Output Casing
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
variable {k : ℕ} (I : SingleCut.Instance k)

def rims (p : Wall I) : Set (Identifier I) := range (rail I p)

theorem census_sheet : Outline (drawing I) (ids I) (rims I) := by
  refine ⟨halfframe I,census I,?_,?_,?_,?_⟩
  · unfold Wall
    rw [Fintype.card_option,extra_count,census]
  · intro p
    have w : (rims I p).toFinset = {rail I p false,rail I p true} := by
      ext x
      rw [Set.mem_toFinset,rims]
      simp only [Set.mem_range,Bool.exists_bool,
        Finset.mem_insert,Finset.mem_singleton]
      exact or_congr eq_comm eq_comm
    rw [w,Finset.card_pair ((rail_pair I p).ne Bool.false_ne_true)]
  · intro p
    obtain ⟨i,t⟩ := seated I p
    refine ⟨i,?_⟩
    rintro _ ⟨b,rfl⟩
    exact t b
  rw [show Sum.elim (ids I) (rims I) = inventory I by
    funext z
    cases z with
    | inl t => rfl
    | inr p => exact named_side I p]
  exact Valence.complete I

def cap (r : Bool) (a : Tag I) : Skin I := if r then Rim.bottom a else Rim.top a

theorem sums (f : Skin I → ℕ) :
    (∑ w, f w) = (∑ a : Tag I, (f (cap I false a) + f (cap I true a))) +
      ∑ p : Wall I, (f (wall I p 0) + f (wall I p 1)) := by
  unfold Skin Rim.Panel Rim.Core Wall
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,
    Fintype.sum_option,Fin.sum_univ_two]
  simp only [cap,Rim.top,Rim.bottom,Repaired.wall,Rim.link,Rim.strip,Bool.false_eq_true,
    ↓reduceIte,Fin.sum_univ_two,Finset.sum_add_distrib]
  abel

theorem at_cap (r : Bool) (a : Tag I) (l : Bool) (x : Identifier I) :
    (l,x) ∈ faceSet I (cap I r a) ↔ l = r ∧ x ∈ ids I a := by
  rw [faceSet,cap,cover_face]
  constructor
  · rintro ⟨y,u,e⟩
    obtain ⟨h,rfl⟩ := Prod.mk.inj e
    exact ⟨h.symm,u⟩
  rintro ⟨rfl,v⟩
  exact ⟨x,v,rfl⟩

def firstEnd (p : Wall I) := endID I p (exchange (mounted I p) (exchange (flip I p) false))
def lastEndAt (p : Wall I) := endID I p (exchange (mounted I p) (exchange (flip I p) true))

theorem wall_ends (p : Wall I) :
    firstEnd I p ≠ lastEndAt I p ∧ rims I p = {firstEnd I p,lastEndAt I p} := by
  have g : endID I p = rail I p := by cases p <;> rfl
  have w := rail_pair I p
  refine ⟨?_,?_⟩
  · rw [firstEnd,lastEndAt,g]
    exact w.ne ((exchange_inj _).ne ((exchange_inj _).ne Bool.false_ne_true))
  rw [firstEnd,lastEndAt,g,rims]
  have a (f : Bool → Identifier I) : range f = {f false,f true} := by
    ext x
    simp only [Set.mem_range,Bool.exists_bool,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [a]
  cases mounted I p <;> cases flip I p <;> first | rfl | exact Set.pair_comm _ _

theorem bottom_wall (p : Wall I) :
    faceSet I (wall I p 0) = {(mounted I p,firstEnd I p),(mounted I p,lastEndAt I p),
      (!(mounted I p),lastEndAt I p)} := by
  rw [faceSet,side_mesh]
  rfl

theorem top_wall (p : Wall I) :
    faceSet I (wall I p 1) = {(mounted I p,firstEnd I p),(!(mounted I p),lastEndAt I p),
      (!(mounted I p),firstEnd I p)} := by
  rw [faceSet,side_mesh]
  rfl

#print axioms census_sheet
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
