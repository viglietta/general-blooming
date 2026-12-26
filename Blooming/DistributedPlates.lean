import DistributedLayout
import DistributedPolygons

noncomputable section
namespace FreeNet.Distributed
open SaddleMount SaddlePolygon
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (z₀ : E)
   (d : Layout (X E V) (Y E V))

theorem fullL (l : L (X E V)) : plateL G j₀ z₀ d l ⊆
    convexHull ℝ (Pair.segmentL d.r (d.row l) (d.A l) ∪ coreL (grid G j₀ z₀ d) l) :=
  convexHull_mono (Set.union_subset_union (Set.Subset.refl _) (seeds_subsetL G j₀ z₀ d l))

theorem inside_plateL (l : L (X E V)) {x y : ℝ} (h : (grid G j₀ z₀ d).insideL l x y) :
    (x,y) ∈ interior (plateL G j₀ z₀ d l) := by
  obtain ⟨a,b,_,_,k,test,v⟩ := h
  exact interior_mono (convexHull_mono Set.subset_union_right)
    (stripL _ l k test a b v)

theorem fullR (k : R (Y E V)) : plateR G j₀ z₀ d k ⊆
    convexHull ℝ (Pair.segmentR d.r (d.col k) (d.B k) ∪ coreR (grid G j₀ z₀ d) k) :=
  convexHull_mono (Set.union_subset_union (Set.Subset.refl _) (seeds_subsetR G j₀ z₀ d k))

theorem inside_plateR (k : R (Y E V)) {x y : ℝ} (h : (grid G j₀ z₀ d).insideR k x y) :
    (x,y) ∈ interior (plateR G j₀ z₀ d k) := by
  obtain ⟨a,b,_,_,l,test,v⟩ := h
  exact interior_mono (convexHull_mono Set.subset_union_right)
    (stripR _ k l test a b v)

theorem plate_extent (l : L (X E V)) (k : R (Y E V)) {y z u w : ℝ}
    (hl : (y,z) ∈ plateL G j₀ z₀ d l) (hr : (u,w) ∈ plateR G j₀ z₀ d k) :
    let p := (grid G j₀ z₀ d).face l k
    p.Extents d.r y z u w ∧ 0 ≤ p.depthL d.r y z ∧ p.depthL d.r y z ≤ 2/d.r^3 ∧
    0 ≤ p.depthR d.r u w ∧ p.depthR d.r u w ≤ 2/d.r^3 := by
  have D := (valid G j₀ z₀ d).design l k
  refine D.hull_extent ?_ ?_ (fullL G j₀ z₀ d l hl) (fullR G j₀ z₀ d k hr)
  · apply Set.union_subset
    · exact D.hinge_left (d.rows l).1 rfl rfl (d.ha l).1 (d.ha l).2 (rect_bands G j₀ z₀ l k).2.1
    · rintro ⟨y,z⟩ ⟨h0,h1,hz,hs⟩
      exact D.core_left (by rw [abs_of_nonneg h0]; exact h1.trans d.jm) hz (hs k)
  · apply Set.union_subset
    · exact D.hinge_right (d.cols k).1 rfl rfl (d.hb k).1 (d.hb k).2 (rect_bands G j₀ z₀ l k).1.1
    · rintro ⟨u,w⟩ ⟨h0,h1,hw,hs⟩
      exact D.core_right (by rw [abs_of_nonneg h0]; exact h1.trans d.im) hw (hs l)

def plateClear : Set (Room E V) :=
  let F := grid G j₀ z₀ d
  {a | ∀ l k y z u w, (y,z) ∈ plateL G j₀ z₀ d l → (u,w) ∈ plateR G j₀ z₀ d k →
    ¬ Pair.Near d.r ((F.face l k).Lft (F.pose a l k) y z)
      ((F.face l k).Rgt (F.pose a l k) u w)}

def plateFree : Set (Room E V) :=
  let F := grid G j₀ z₀ d
  {a | ∀ l k y z u w, (y,z) ∈ plateL G j₀ z₀ d l → (u,w) ∈ plateR G j₀ z₀ d k →
    (F.face l k).Lft (F.pose a l k) y z ≠ (F.face l k).Rgt (F.pose a l k) u w}

theorem plate_strong :
    clear G j₀ z₀ ⊆ plateClear G j₀ z₀ d := by
  intro a h l k y z u w hl hr
  have bounds := pair_bounds h.1.1 h.1.2.1 h.1.2.2 l k
  have D := valid G j₀ z₀ d
  obtain ⟨ext,lq,lq',rq,rq'⟩ := plate_extent G j₀ z₀ d l k hl hr
  refine (D.design l k).chart_clear ext lq lq' rq rq' (D.hm l) (D.hn k) bounds.1 bounds.2 ?_
  intro test
  exact margin G j₀ z₀ h (l := l) (k := k) (by rw [D.table,test]; rfl)

theorem plate_safe : plateClear G j₀ z₀ d ⊆ plateFree G j₀ z₀ d := by
  intro a ha l k y z u w hl hr eq
  apply ha l k y z u w hl hr
  rw [eq]
  have := d.small.pos
  constructor <;> simp only [sub_self,abs_zero] <;> positivity

theorem plate_weak : plateFree G j₀ z₀ d ⊆ (grid G j₀ z₀ d).free := by
  intro a ha l k y z u w hl hr
  exact ha l k y z u w (interior_subset (inside_plateL G j₀ z₀ d l hl))
    (interior_subset (inside_plateR G j₀ z₀ d k hr))

def interiorFree : Set (Room E V) :=
  let F := grid G j₀ z₀ d
  {a | ∀ l k y z u w, (y,z) ∈ interior (plateL G j₀ z₀ d l) →
    (u,w) ∈ interior (plateR G j₀ z₀ d k) →
    (F.face l k).Lft (F.pose a l k) y z ≠ (F.face l k).Rgt (F.pose a l k) u w}

theorem strict_loose : plateFree G j₀ z₀ d ⊆ interiorFree G j₀ z₀ d :=
  fun _ h l k y z u w a b => h l k y z u w (interior_subset a) (interior_subset b)

theorem loose_free : interiorFree G j₀ z₀ d ⊆ (grid G j₀ z₀ d).free := by
  intro a ha l k y z u w hl hr
  exact ha l k y z u w (inside_plateL G j₀ z₀ d l hl) (inside_plateR G j₀ z₀ d k hr)

theorem force {F : Grid (X E V) (Y E V)} (D : Valid G j₀ z₀ F)
    (a : Room E V) (h : a ∈ F.free) (hb : ClosedBox a) : misses G j₀ z₀ a := by
  intro l k A B e ha hk
  rw [D.table] at e
  split at e
  case isFalse => contradiction
  case isTrue test =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have bounds := pair_bounds hb.1 hb.2.1 hb.2.2 l k
    let f := fun q => ∃ d, d ≠ k ∧ q = F.face l d
    let g := fun q => ∃ d, d ≠ l ∧ q = F.face d k
    have lft : ∀ q, f q → (F.face l k).OtherLeft q := by
      rintro _ ⟨d,hd,rfl⟩
      exact D.left l k d hd
    have rgt : ∀ q, g q → (F.face l k).OtherRight q := by
      rintro _ ⟨d,hd,rfl⟩
      exact D.right l k d hd
    obtain ⟨i₀,i₁⟩ := D.rows l k
    obtain ⟨j₀',j₁⟩ := D.cols l k
    obtain ⟨y,z,u,w,⟨a₁,a₂,a₃,a₄,a₅⟩,⟨b₁,b₂,b₃,b₄,b₅⟩,oL,oR,eq,_⟩ :=
      (D.design l k).sparse_core_crossing (D.hm l) (D.hn k) test ha hk
        (bounds.1.trans (by norm_num)) (bounds.2.trans (by norm_num))
        i₀ i₁ j₀' j₁ lft rgt
    refine h l k y z u w ⟨a₁,a₂,a₃,?_,k,test,oL⟩ ⟨b₁,b₂,b₃,?_,l,test,oR⟩ eq
    · intro d
      by_cases hd : d = k
      · subst d; exact a₄
      · exact a₅ _ ⟨d,hd,rfl⟩
    · intro d
      by_cases hd : d = l
      · subst d; exact b₄
      · exact b₅ _ ⟨d,hd,rfl⟩

end FreeNet.Distributed
