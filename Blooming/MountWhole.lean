import SparseBladeBound

noncomputable section
namespace SaddleMount
open FreeNet

variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

def plateL (l : L E) :=
  convexHull ℝ (Pair.segmentL d.r (d.row l) (d.A l) ∪ seedsL (d.build G j₀) l)
def plateR (k : R V) :=
  convexHull ℝ (Pair.segmentR d.r (d.col k) (d.B k) ∪ seedsR (d.build G j₀) k)

theorem fullL (l : L E) : plateL d G j₀ l ⊆
    convexHull ℝ (Pair.segmentL d.r (d.row l) (d.A l) ∪ coreL (d.build G j₀) l) :=
  convexHull_mono (Set.union_subset_union (Set.Subset.refl _) (seeds_subsetL d G j₀ l))

theorem inside_plateL (l : L E) {x y : ℝ} (h : (d.build G j₀).insideL l x y) :
    (x,y) ∈ interior (plateL d G j₀ l) := by
  obtain ⟨a,b,_,_,k,test,v⟩ := h
  exact interior_mono (convexHull_mono Set.subset_union_right)
    (stripL _ l k test a b v)

theorem fullR (k : R V) : plateR d G j₀ k ⊆
    convexHull ℝ (Pair.segmentR d.r (d.col k) (d.B k) ∪ coreR (d.build G j₀) k) :=
  convexHull_mono (Set.union_subset_union (Set.Subset.refl _) (seeds_subsetR d G j₀ k))

theorem inside_plateR (k : R V) {x y : ℝ} (h : (d.build G j₀).insideR k x y) :
    (x,y) ∈ interior (plateR d G j₀ k) := by
  obtain ⟨a,b,_,_,l,test,v⟩ := h
  exact interior_mono (convexHull_mono Set.subset_union_right)
    (stripR _ k l test a b v)

theorem plate_extent (l : L E) (k : R V) {y z u w : ℝ}
    (hl : (y,z) ∈ plateL d G j₀ l) (hr : (u,w) ∈ plateR d G j₀ k) :
    let p := (d.build G j₀).face l k
    p.Extents d.r y z u w ∧ 0 ≤ p.depthL d.r y z ∧ p.depthL d.r y z ≤ 2/d.r^3 ∧
    0 ≤ p.depthR d.r u w ∧ p.depthR d.r u w ≤ 2/d.r^3 := by
  have D := (d.valid G j₀).design l k
  refine D.hull_extent ?_ ?_ (fullL d G j₀ l hl) (fullR d G j₀ k hr)
  · apply Set.union_subset
    · exact D.hinge_left (d.rows l).1 rfl rfl (d.ha l).1 (d.ha l).2 (rect_bands G j₀ l k).2.1
    · rintro ⟨y,z⟩ ⟨h0,h1,hz,hs⟩
      exact D.core_left (by rw [abs_of_nonneg h0]; exact h1.trans d.jm) hz (hs k)
  · apply Set.union_subset
    · exact D.hinge_right (d.cols k).1 rfl rfl (d.hb k).1 (d.hb k).2 (rect_bands G j₀ l k).1.1
    · rintro ⟨u,w⟩ ⟨h0,h1,hw,hs⟩
      exact D.core_right (by rw [abs_of_nonneg h0]; exact h1.trans d.im) hw (hs l)

def plateClear : Set (State E V) :=
  let F := d.build G j₀
  {a | ∀ l k y z u w, (y,z) ∈ plateL d G j₀ l → (u,w) ∈ plateR d G j₀ k →
    ¬ Pair.Near d.r ((F.face l k).Lft (F.pose a l k) y z)
      ((F.face l k).Rgt (F.pose a l k) u w)}

def plateFree : Set (State E V) :=
  let F := d.build G j₀
  {a | ∀ l k y z u w, (y,z) ∈ plateL d G j₀ l → (u,w) ∈ plateR d G j₀ k →
    (F.face l k).Lft (F.pose a l k) y z ≠ (F.face l k).Rgt (F.pose a l k) u w}

theorem plate_strong (hs : ∀ j, (G.gate j).simple) :
    G.clear j₀ ⊆ plateClear d G j₀ := by
  intro a h l k y z u w hl hr
  have bounds := pair_bounds h.1.1 h.1.2.1 h.1.2.2 l k
  have D := d.valid G j₀
  obtain ⟨ext,lq,lq',rq,rq'⟩ := plate_extent d G j₀ l k hl hr
  refine (D.design l k).chart_clear ext lq lq' rq rq' (D.hm l) (D.hn k) bounds.1 bounds.2 ?_
  intro test
  exact G.margin hs h (l := l) (k := k) (by rw [D.table,test]; rfl)

theorem plate_safe : plateClear d G j₀ ⊆ plateFree d G j₀ := by
  intro a ha l k y z u w hl hr eq
  apply ha l k y z u w hl hr
  rw [eq]
  have := d.small.pos
  constructor <;> simp only [sub_self,abs_zero] <;> positivity

theorem plate_weak : plateFree d G j₀ ⊆ (d.build G j₀).free := by
  intro a ha l k y z u w hl hr
  exact ha l k y z u w (interior_subset (inside_plateL d G j₀ l hl))
    (interior_subset (inside_plateR d G j₀ k hr))

theorem plates_iff [Finite E] [Finite V] (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a) (S : Set (State E V))
    (lo : plateClear d G j₀ ⊆ S) (hi : S ⊆ (d.build G j₀).free) :
    JoinedIn S (G.start a) Network.released ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  G.signal_iff j₀ hp ha S ((plate_strong d G j₀ hs).trans lo)
    (fun r h => (d.valid G j₀).weak hs r (hi h))

theorem mounted_plates [Fintype E] [Fintype V] (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    (JoinedIn (plateFree (paper E V) G j₀) (G.start a) Network.released ↔
       Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) ∧
    (JoinedIn (plateClear (paper E V) G j₀) (G.start a) Network.released ↔
       Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) := by
  have l := plate_safe (paper E V) G j₀
  have h := plate_weak (paper E V) G j₀
  exact ⟨plates_iff _ G j₀ hs hp ha _ l h,
    plates_iff _ G j₀ hs hp ha _ (Set.Subset.refl _) (l.trans h)⟩

theorem plate_release (l : L E) (k : R V) {y z u w a b : ℝ}
    (hl : (y,z) ∈ plateL d G j₀ l) (hr : (u,w) ∈ plateR d G j₀ k)
    (ha : |a| ≤ 2/d.r^3) (amin : -(20*d.r^24) ≤ a)
    (hb : 0 ≤ b) (bmax : b ≤ 2/d.r^3) :
    let F := d.build G j₀
    let p := F.face l k
    ¬ Pair.Near d.r (p.leftMove y z a b) (p.Rgt (p.chart d.r (F.m l) (F.n k) 5 5) u w) := by
  obtain ⟨ext,_,_,rq,rq'⟩ := plate_extent d G j₀ l k hl hr
  have D := d.valid G j₀
  exact (D.design l k).release_clear ext rq rq' (D.hn k) (rect_bands G j₀ l k).2.2
    ha amin hb bmax

#print axioms SaddleMount.plate_extent
#print axioms SaddleMount.mounted_plates
#print axioms SaddleMount.plate_release

end SaddleMount
