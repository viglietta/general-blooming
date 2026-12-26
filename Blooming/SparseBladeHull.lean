import PolygonSupports

noncomputable section
namespace SaddleMount
open FreeNet SaddlePolygon

private theorem along {C : Set Point} (c : Convex ℝ C) {a b x : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (g : ℝ → ℝ)
    (aff : ∀ u v : ℝ, u+v=1 → g (u*a+v*b) = u*g a+v*g b)
    (p : (a,g a) ∈ C) (q : (b,g b) ∈ C) : (x,g x) ∈ C := by
  obtain ⟨u,v,hu,hv,e,h⟩ := weighted ha hb
  rw [← h,aff u v e]
  exact c p q hu hv e

private theorem vert {C : Set Point} (c : Convex ℝ C) {x a b y : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (p : (x,a) ∈ C) (q : (x,b) ∈ C) : (x,y) ∈ C := by
  apply vertical_between c (s := 1) (a := a) (b := b) (one_mul _)
  all_goals simp only [one_mul]; assumption

variable {E V : Type} (F : Grid E V)

theorem stripL (l : L E) (k : R V) (test : (F.face l k).tested = true)
    {x y : ℝ} (a : 0 < x) (b : x < F.jmax+1) (h : (F.face l k).openL F.r x y) :
    (x,y) ∈ interior (convexHull ℝ (seedsL F l)) := by
  let p := F.face l k
  let S : Set Point := {v | 0 < v.1 ∧ v.1 < F.jmax+1 ∧ p.openL F.r v.1 v.2}
  have op : IsOpen S := by
    simp only [S,Pair.openL,Set.ofPred_and]
    repeat' apply IsOpen.inter
    all_goals apply isOpen_lt <;> (try unfold Pair.cutL) <;> fun_prop
  refine interior_maximal ?_ op (show (x,y) ∈ S from ⟨a,b,h⟩)
  rintro ⟨u,w⟩ ⟨l0,l1,l2,l3,l4,l5⟩
  have c := convex_convexHull ℝ (seedsL F l)
  have roof : (u,F.r^6) ∈ convexHull ℝ (seedsL F l) := by
    apply along c l0.le l1.le (fun _ => F.r^6)
    · intro r t e
      rw [← add_mul,e,one_mul]
    · exact subset_convexHull ℝ _ ⟨.inl false,rfl⟩
    · exact subset_convexHull ℝ _ ⟨.inl true,rfl⟩
  have chord : (u,p.cutL u) ∈ convexHull ℝ (seedsL F l) := by
    apply along c l2.le l3.le p.cutL
    · intro r t e
      rw [show r = 1-t by linarith]
      unfold Pair.cutL
      ring
    · exact subset_convexHull ℝ _ ⟨.inr (⟨k,test⟩,false),rfl⟩
    · exact subset_convexHull ℝ _ ⟨.inr (⟨k,test⟩,true),rfl⟩
  exact vert c l4.le l5.le chord roof

theorem stripR (k : R V) (l : L E) (test : (F.face l k).tested = true)
    {x y : ℝ} (a : 0 < x) (b : x < F.imax+1) (h : (F.face l k).openR F.r x y) :
    (x,y) ∈ interior (convexHull ℝ (seedsR F k)) := by
  let p := F.face l k
  let S : Set Point := {v | 0 < v.1 ∧ v.1 < F.imax+1 ∧ p.openR F.r v.1 v.2}
  have op : IsOpen S := by
    simp only [S,Pair.openR,Set.ofPred_and]
    repeat' apply IsOpen.inter
    all_goals apply isOpen_lt <;> (try unfold Pair.cutR) <;> fun_prop
  refine interior_maximal ?_ op (show (x,y) ∈ S from ⟨a,b,h⟩)
  rintro ⟨u,w⟩ ⟨l0,l1,l2,l3,l4,l5⟩
  have c := convex_convexHull ℝ (seedsR F k)
  have roof : (u,-(F.r^6)) ∈ convexHull ℝ (seedsR F k) := by
    apply along c l0.le l1.le (fun _ => -(F.r^6))
    · intro r t e
      rw [← add_mul,e,one_mul]
    · exact subset_convexHull ℝ _ ⟨.inl false,rfl⟩
    · exact subset_convexHull ℝ _ ⟨.inl true,rfl⟩
  have chord : (u,p.cutR u) ∈ convexHull ℝ (seedsR F k) := by
    apply along c l2.le l3.le p.cutR
    · intro r t e
      rw [show r = 1-t by linarith]
      unfold Pair.cutR
      ring
    · exact subset_convexHull ℝ _ ⟨.inr (⟨l,test⟩,false),rfl⟩
    · exact subset_convexHull ℝ _ ⟨.inr (⟨l,test⟩,true),rfl⟩
  exact vert c l4.le l5.le roof chord

end SaddleMount
