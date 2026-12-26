import GateGeoChord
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
variable {A B : Set Point}

def both (A : Set Point) := tag '' A ∪ (fun p => -tag p) '' A

theorem annihilate (v : Env 4) :
    cone (both A) v ↔ ∀ p ∈ A, Compile.dot (tag p) v = 0 := by
  have e (p : Point) : Compile.dot (-tag p) v = -Compile.dot (tag p) v := by
    simp [Compile.dot,Finset.sum_neg_distrib]
  rw [both,cone_union]
  simp only [cone,Set.forall_mem_image,e,neg_nonneg]
  exact ⟨fun ⟨u,l⟩ p h => le_antisymm (l h) (u h),
    fun y => ⟨fun _ h => (y _ h).ge,fun _ h => (y _ h).le⟩⟩

def ann (A : Set Point) := ∃ v, cone (both A) v ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0)

theorem plane : PlanarFace A ↔ ann A := by
  constructor
  · rintro ⟨p,q,n,l⟩
    let v := form ((sqDist p 0-sqDist q 0)/2) (q-p)
    refine ⟨v,(annihilate _).mpr ?_,?_⟩
    · intro r h
      rw [eval_tag]
      have z := l r h
      simp [v,form,Separation.eval,sqDist] at z ⊢
      linarith only [z]
    by_contra! e
    simp [v,form,sub_eq_zero] at e
    exact n (Prod.ext e.1.symm (Prod.ext e.2.1.symm e.2.2.symm))
  rintro ⟨v,h,e⟩
  have z : ∃ p : Point, v 1*p.1+v 2*p.2.1+v 3*p.2.2 = -v 0 := by
    rcases e with d|d|d
    · exact ⟨(-v 0/v 1,0,0),by simp [mul_div_cancel₀ _ d]⟩
    · exact ⟨(0,-v 0/v 2,0),by simp [mul_div_cancel₀ _ d]⟩
    exact ⟨(0,0,-v 0/v 3),by simp [mul_div_cancel₀ _ d]⟩
  obtain ⟨p,m⟩ := z
  let u : Point := (v 1,v 2,v 3)
  refine ⟨p+u,p-u,?_,?_⟩
  · intro f
    have g : u = -u := add_left_cancel (by rw [← sub_eq_add_neg];exact f : p+u=p+ -u)
    rcases e with d|d|d
    · have l : v 1 = -v 1 := congrArg Prod.fst g
      exact d (by linarith)
    · have l : v 2 = -v 2 := congrArg (fun x => x.2.1) g
      exact d (by linarith)
    have l : v 3 = -v 3 := congrArg (fun x => x.2.2) g
    exact d (by linarith)
  intro r hr
  have l := (annihilate _).mp h _ hr
  rw [eval_tag] at l
  simp [sqDist,u,Separation.eval] at l ⊢
  linarith only [m,l]

theorem ann_hull (v : Env 4) :
    cone (both (convexHull ℝ A)) v ↔ cone (both A) v := by
  rw [annihilate,annihilate]
  refine ⟨fun g _ h => g _ (subset_convexHull ℝ A h),?_⟩
  simp only [eval_tag]
  intro g r h
  let c : Point := (v 1,v 2,v 3)
  have a : 0 ≤ Separation.eval c (v 0) r :=
    convexHull_min (s:=A) (t:={p | 0 ≤ Separation.eval c (v 0) p})
      (fun _ e => (g _ e).ge) (Separation.convex_sign _ _) h
  have y : 0 ≤ Separation.eval (-c) (-(v 0)) r := by
    apply convexHull_min (s:=A) (t:={p | 0 ≤ Separation.eval (-c) (-(v 0)) p}) _
      (Separation.convex_sign _ _) h
    intro p hp
    have e := g p hp
    change 0 ≤ Separation.eval (-c) (-(v 0)) p
    simp [c,Separation.eval] at e ⊢
    linarith only [e]
  simp [c,Separation.eval] at a y ⊢
  linarith only [a,y]

theorem plane_hull (A : Set Point) : PlanarFace (convexHull ℝ A) ↔ PlanarFace A := by
  simp only [plane,ann,ann_hull]

theorem plane_union (A B : Set Point) :
    PlanarFace (convexHull ℝ A ∪ convexHull ℝ B) ↔ PlanarFace (A ∪ B) := by
  have e (A B : Set Point) (v : Env 4) :
      cone (both (A ∪ B)) v ↔ cone (both A) v ∧ cone (both B) v := by
    simp [annihilate,or_imp,forall_and]
  simp only [plane,ann,e,ann_hull]

def axis (i : Fin 4) : Env 4 := fun j => if i=j then 1 else 0

theorem detect (A : Set Point) :
    PlanarFace A ↔ fail (both A) (axis 1) ∨ fail (both A) (axis 2) ∨ fail (both A) (axis 3) := by
  have ax (v : Env 4) (i : Fin 4) : Compile.dot (axis i) v = v i := by
    simp [Compile.dot,axis,ite_mul]
  have e (v : Env 4) (h : cone (both A) v) (i : Fin 4) (a : v i ≠ 0) :
      fail (both A) (axis i) := by
    rcases a.lt_or_gt with y|y
    · exact ⟨v,h,by rw [ax];exact y⟩
    refine ⟨-v,(annihilate _).mpr ?_,by rw [ax];exact neg_neg_of_pos y⟩
    intro p m
    have g := (annihilate _).mp h _ m
    simp [Compile.dot,Finset.sum_neg_distrib] at g ⊢
    exact g
  rw [plane]
  constructor
  · rintro ⟨v,h,y|y|y⟩
    · exact Or.inl (e v h _ y)
    · exact Or.inr (Or.inl (e v h _ y))
    exact Or.inr (Or.inr (e v h _ y))
  simp only [fail,ax]
  rintro (⟨v,h,l⟩|⟨v,h,l⟩|⟨v,h,l⟩)
  · exact ⟨v,h,Or.inl l.ne⟩
  · exact ⟨v,h,Or.inr (Or.inl l.ne)⟩
  exact ⟨v,h,Or.inr (Or.inr l.ne)⟩

variable {S T : X → Set Point}

theorem Cloud.plane (h : Cloud s S) : Can s (fun x => PlanarFace (S x)) := by
  have b : Rows s (fun x => both (S x)) :=
    (h.image (K:=Row) (fun _ => tag) (fun _ _ _ a => a.tag)).union
      (h.image (K:=Row) (fun _ p => -tag p) (fun _ _ _ a => a.tag.neg))
  have e (i : Fin 4) : Row s (fun _ => axis i) := by
    intro j
    by_cases w : i=j
    · simpa [axis,w] using RealQ.one s
    simpa [axis,w] using RealQ.zero s
  exact ((b.fail (e 1)).either ((b.fail (e 2)).either (b.fail (e 3)))).change fun _ =>
    (detect _).symm

theorem Cloud.planar (h : Cloud s S) : Can s (fun x => PlanarFace (convexHull ℝ (S x))) :=
  h.plane.change fun _ => (plane_hull _).symm

theorem Cloud.nonflat (h : Cloud s S) (g : Cloud s T) :
    Can s (fun x => (convexHull ℝ (S x) ∩ convexHull ℝ (T x)).Nonempty →
      ¬ PlanarFace (convexHull ℝ (S x) ∪ convexHull ℝ (T x))) :=
  (h.hit g).imp ((Cloud.plane (h.union g)).no.change fun _ => not_congr (plane_union _ _).symm)

#print axioms Cloud.nonflat
end ContinuousBlooming.Drawings.Integer.Gate
end
