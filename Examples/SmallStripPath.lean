import StripMarks
import LockProjection

noncomputable section
namespace SmallLock
open SaddleShell

theorem bisector_mix {p q x y : Point}
    (hp : sqDist p x = sqDist p y) (hq : sqDist q x = sqDist q y) (s : ℝ) :
    sqDist (mix3 p q s) x = sqDist (mix3 p q s) y := by
  simp only [mix3, sqDist] at hp hq ⊢
  linear_combination (1-s) * hp + s * hq

private theorem strip_plane {R S u b v c : Point} (h : PlanarFace {R,S,u,b,v,c}) :
    PlanarFace {R,S,stripX u b,stripX v c} := by
  obtain ⟨x,y,hne,plane⟩ := h
  refine ⟨x,y,hne,?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact plane _ (by simp)
  · exact plane _ (by simp)
  · exact bisector_mix (plane u (by simp)) (plane b (by simp)) _
  · exact bisector_mix (plane v (by simp)) (plane c (by simp)) _

variable {O R S U B L V C K : Point} {u b l v c k : ℝ → Point}

def StripSeparate (R S : Point) (u b l : ℝ → Point) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i ∈ Set.Ioo (0:ℝ) 1, ∀ j ∈ Set.Ioo (0:ℝ) 1,
    ∀ m ∈ Set.Ioo (0:ℝ) 1, mix3 (mix3 (u t) (b t) i) (l t) j ≠ mix3 R S m

def StripApart (u b l v c k : ℝ → Point) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i ∈ Set.Ioo (0:ℝ) 1, ∀ j ∈ Set.Ioo (0:ℝ) 1,
    ∀ m ∈ Set.Ioo (0:ℝ) 1, ∀ n ∈ Set.Ioo (0:ℝ) 1,
      mix3 (mix3 (u t) (b t) i) (l t) j ≠ mix3 (mix3 (v t) (c t) m) (k t) n

private theorem apart_marks (sep : StripApart u b l v c k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 4)
    (left : StripMarks R (u t) (b t) (l t)) (right : StripMarks S (v t) (c t) (k t))
    (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    mix3 (stripX (u t) (b t)) (stripA (u t) (b t) (l t)) s ≠
    mix3 (stripX (v t) (c t)) (stripA (v t) (c t) (k t)) s := by
  obtain ⟨i,hi,j,hj,hx⟩ := left.arc hs
  obtain ⟨m,hm,n,hn,hy⟩ := right.arc hs
  rw [hx,hy]
  exact sep t ht i hi j hj m hm n hn

theorem strip_lock (hR : R.2.2 = -1) (hS : S.2.2 = -1)
    (hl : StripInit O R U B L) (hr : StripInit O S V C K)
    (gap : (199/100:ℝ)^2 < stripH R S)
    (initial : (rawChart R S (stripX U B) (stripX V C)
      (stripA U B L) (stripA V C K)).Ordered)
    (left : SideMotion O R U B L u b l) (right : SideMotion O S V C K v c k)
    (avoidL : StripSeparate R S u b l) (avoidR : StripSeparate R S v c k)
    (avoidLR : StripApart u b l v c k)
    (flat : PlanarFace {R,S,u 4,b 4,v 4,c 4}) : False := by
  let X := fun t => stripX (u t) (b t)
  let Y := fun t => stripX (v t) (c t)
  let A := fun t => stripA (u t) (b t) (l t)
  let E := fun t => stripA (v t) (c t) (k t)
  let f := fun t => chart R S (X t) (Y t) (A t) (E t)
  have a (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) := strip_marks hR hl (left.rigid t ht)
  have e (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) := strip_marks hS hr (right.rigid t ht)
  obtain ⟨cX,cA⟩ := left.cont_marks hR hl
  obtain ⟨cY,cE⟩ := right.cont_marks hS hr
  have hc : Chart.Regular f := chart_regular (fun _ => R) (fun _ => S) X Y A E
    continuousOn_const continuousOn_const cX cY cA cE (fun _ _ => gap)
    (fun t ht => (a t ht).hi) (fun t ht => (e t ht).hi)
  have hs : ∀ t ∈ Set.Icc (0:ℝ) 4, (f t).Safe := by
    intro t ht
    have al := a t ht
    have er := e t ht
    exact chart_safe gap al.lo al.hi er.lo er.hi al.near er.near hR hS al.x er.x al.a er.a
      (avoidL t ht _ al.i _ al.j) (avoidR t ht _ er.i _ er.j) (apart_marks avoidLR ht al er)
  have hi : (f 0).Ordered := by
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 4 := by norm_num
    apply chart_ordered gap (a 0 h0).hi (e 0 h0).hi
    simpa only [A,E,left.su,left.sb,left.sl,right.su,right.sb,right.sl] using initial
  have h4 : (4:ℝ) ∈ Set.Icc (0:ℝ) 4 := by norm_num
  apply order_lock f hc hs hi
  exact chart_planar hR hS (a 4 h4).x (e 4 h4).x (strip_plane flat)

end SmallLock
