import GateGeoEdge
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open Set
variable {α : Type} {D : Data α} {p q : Point × Point} {i j : α}

theorem small_proper {S T A : Set Point} (sub : A.Subsingleton) (n : ¬ S.Subsingleton)
    (e : S ∩ T = convexHull ℝ A) (a : ∀ p ∈ A, IsCorner S p) :
    ProperFace S (S ∩ T) := by
  have g : S ∩ T ⊆ A := by
    rw [e]
    exact convexHull_min Subset.rfl (Set.Subsingleton.convex sub)
  refine ⟨⟨inter_subset_left,fun m => n (fun _ e _ f => sub (g (m e)) (g (m f)))⟩,?_,?_⟩
  · rw [e]
    exact convex_convexHull ℝ _
  intro x hx y hy t l u
  obtain ⟨p,q⟩ := (a _ (g u)).2 _ hx _ hy _ l rfl
  exact ⟨p.symm ▸ u,q.symm ▸ u⟩

theorem common_pair (b : Net D) {x : Point}
    (f : x ∈ points D true i ∩ points D true j) :
    ∃ u ∈ D i, u ∈ D j ∧ u.2 = x := by
  obtain ⟨p,c,e⟩ := f.1
  obtain ⟨q,l,k⟩ := f.2
  change p.2 = x at e
  change q.2 = x at k
  exact ⟨p,c,(b.pins _ _ _ c _ l (e.trans k.symm)).1.symm ▸ l,e⟩

namespace Surface
variable (h : Surface D)
include h

theorem shared_seam (b : Net D) (e : hinge D i j) :
    ∃ p ∈ D i, p ∈ D j ∧ ∃ q ∈ D i, q ∈ D j ∧ p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
      polygon D i ∩ polygon D j = edge p.1 q.1 ∧
      sheet D true i ∩ sheet D true j = edge p.2 q.2 := by
  obtain ⟨x,hx,y,hy,g⟩ := Finset.one_lt_card.mp e.2
  have k {r : Point} (a : r ∈ targets D i ∩ targets D j) :
      r ∈ points D true i ∩ points D true j := by
    rw [←targets_set,←targets_set,←Finset.coe_inter]; exact a
  obtain ⟨p,a,c,rfl⟩ := common_pair b (k hx)
  obtain ⟨q,l,d,rfl⟩ := common_pair b (k hy)
  have w {u : Point × Point} {m : α} (z : u ∈ D m) : IsCorner (polygon D m) u.1 :=
    h.extreme m _ ⟨_,z,rfl⟩
  have v {u : Point × Point} {m : α} (z : u ∈ D m) : u ∈ joined D m :=
    subset_convexHull ℝ _ z
  have ne : p.1 ≠ q.1 := fun t => g ((h.matched (v a) (v l)).mp t)
  have u := edge_of_two (h.exactJoint _ _ e.1) ne (w a) (w l) (w c).1 (w d).1
  refine ⟨p,a,c,q,l,d,ne,g,u,Subset.antisymm ?_ ?_⟩
  · rw [h.contact]
    apply convexHull_min _ (edge_convex _ _)
    intro z hz
    obtain ⟨r,m,n,rfl⟩ := common_pair b hz
    exact (h.edge_iff (v a) (v l) (v m)).mp (by rw [←u];exact ⟨(w m).1,(w n).1⟩)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨second_full (paired_mix (v a) (v l) ht),second_full (paired_mix (v c) (v d) ht)⟩

theorem developed_face (b : Net D) (n : i ≠ j) :
    CommonFace (sheet D true i) (sheet D true j) := by
  by_cases g : hinge D i j
  · obtain ⟨p,a,c,q,l,d,_,w,e,v⟩ := h.shared_seam b g
    have z := h.exactJoint _ _ n
    have m := z.1
    have k := z.2.1
    rw [e] at m k
    have R {u : Point × Point} {r : α} (o : u ∈ D r) :
        IsCorner (sheet D true r) u.2 := h.projected _ ⟨_,o,rfl⟩
    have S {u : Point × Point} {r : α} (o : u ∈ D r) :
        u ∈ joined D r := subset_convexHull ℝ _ o
    unfold CommonFace
    rw [v]
    exact ⟨h.edge_proper (S a) (S l) m,h.edge_proper (S c) (S d) k,
      Or.inr (Or.inr ⟨p.2,q.2,w,rfl,R a,R l,R c,R d,
      fun _ u => ⟨no_mid_corner w (R a).1 (R l).1 u,no_mid_corner w (R c).1 (R d).1 u⟩⟩)⟩
  have a := (small_hinge n).mp g
  have c := h.contact true i j
  exact one_corner a (subset_of_eq c)
    (fun _ l => ⟨h.projected i l.1,h.projected j l.2⟩)
    (small_proper a (h.nontrivial _) c (fun _ l => h.projected i l.1))
    (by rw [inter_comm]; exact small_proper a (h.nontrivial _) (by rw [inter_comm];exact c) (fun _ l => h.projected j l.2))

theorem physical_hinge (b : Net D) (n : i ≠ j) :
    hinge D i j ↔ (sheet D true i ∩ sheet D true j).Nontrivial := by
  constructor
  · intro a
    obtain ⟨p,_,_,q,_,_,_,w,_,f⟩ := h.shared_seam b a
    rw [f]
    exact ⟨_,(edge_ends _ _).1,_,(edge_ends _ _).2,w⟩
  intro a
  by_contra y
  have u := (small_hinge n).mp y
  rw [h.contact] at a
  have e := convexHull_min Subset.rfl (Set.Subsingleton.convex (𝕜:=ℝ) u)
  exact a.not_subsingleton (fun _ q _ r => u (e q) (e r))

#print axioms shared_seam
#print axioms developed_face
#print axioms physical_hinge
end Surface
end ContinuousBlooming.Drawings.Integer.Gate
end
