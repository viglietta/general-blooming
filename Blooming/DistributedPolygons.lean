import DistributedGrid
import PolygonBoundaryOutput

noncomputable section
namespace FreeNet.Distributed
open SaddleMount SaddlePolygon
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (z₀ : E)
   (d : Layout (X E V) (Y E V))

def plateL (l : L (X E V)) :=
  convexHull ℝ (Pair.segmentL d.r (d.row l) (d.A l) ∪ seedsL (grid G j₀ z₀ d) l)
def plateR (k : R (Y E V)) :=
  convexHull ℝ (Pair.segmentR d.r (d.col k) (d.B k) ∪ seedsR (grid G j₀ z₀ d) k)

theorem thickL (l : L (X E V)) :
    (interior (convexHull ℝ (seedsL (grid G j₀ z₀ d) l))).Nonempty := by
  let F := grid G j₀ z₀ d
  obtain ⟨k,test⟩ : ∃ k, (F.face l k).tested = true := by
    change ∃ k, (rect G j₀ z₀ l k).isSome = true
    rcases l with (i|⟨k,c⟩)|_|_|_|_|_
    · exact ⟨.b (.inr (index (.inl i),false)),by simp [rect]⟩
    · exact ⟨.b (.inr (k,false)),by simp [rect]⟩
    · exact ⟨.p,rfl⟩
    · exact ⟨.p,rfl⟩
    · exact ⟨.p,rfl⟩
    · exact ⟨.b (.inr (⟨last E V,by omega⟩,false)),by simp [rect]⟩
    · exact ⟨.b (.inr (⟨last E V,by omega⟩,false)),by simp [rect]⟩
  let p := F.face l k
  have D : p.Design F.r := (valid G j₀ z₀ d).design l k
  have v := (rect_bands G j₀ z₀ l k).2
  obtain ⟨x,a,b⟩ := exists_between D.loL_lt
  obtain ⟨h1,h2,h3,_⟩ := D.chordL test (d.cols k).1 (d.cols k).2 v.1 v.2 a.le b.le
  obtain ⟨y,h4,h5⟩ := exists_between h3
  exact ⟨(x,y),stripL F l k test h1 h2 ⟨a,b,h4,h5⟩⟩

theorem thickR (k : R (Y E V)) :
    (interior (convexHull ℝ (seedsR (grid G j₀ z₀ d) k))).Nonempty := by
  let F := grid G j₀ z₀ d
  obtain ⟨l,test⟩ : ∃ l, (F.face l k).tested = true := by
    change ∃ l, (rect G j₀ z₀ l k).isSome = true
    rcases k with (i|⟨l,c⟩)|_|_|_
    · exact ⟨.x (.inr (index (.inr i),false)),by simp [rect]⟩
    · exact ⟨.x (.inr (l,false)),by simp [rect]⟩
    all_goals exact ⟨.s,rfl⟩
  let p := F.face l k
  have D : p.Design F.r := (valid G j₀ z₀ d).design l k
  have v := (rect_bands G j₀ z₀ l k).1
  obtain ⟨x,a,b⟩ := exists_between D.loR_lt
  obtain ⟨h1,h2,h3,_⟩ := D.chordR test (d.rows l).1 (d.rows l).2 v.1 v.2 a.le b.le
  obtain ⟨y,h4,h5⟩ := exists_between h3
  exact ⟨(x,y),stripR F k l test h1 h2 ⟨a,b,h4,h5⟩⟩

theorem outlineL
    (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 2)
    (l : L (X E V)) :
    ∃ P : Boundary.Outline (plateL G j₀ z₀ d l), P.verts.card ≤ 14 := by
  have full : (interior (plateL G j₀ z₀ d l)).Nonempty :=
    (thickL G j₀ z₀ d l).mono (interior_mono (convexHull_mono Set.subset_union_right))
  have ex : ∃ g : Slots (Across G j₀ z₀ l) → Point,
      plateL G j₀ z₀ d l = convexHull ℝ (Set.range g) := by
    unfold plateL seedsL
    rw [hinge_left]
    obtain ⟨h,eq,_⟩ := sparse_plate (sparseEnds (d.jmax+1) ((d.r^6))
      (fun k : Across G j₀ z₀ l => ((grid G j₀ z₀ d).face l k.val).tipL))
      (midpoint d.r (d.row l)) (lineL d.r (d.row l) (d.A l))
    exact ⟨h,eq⟩
  obtain ⟨g,hg⟩ := ex
  obtain ⟨P,h,_⟩ := Boundary.from_list g hg full
  have h' := across_bound G j₀ z₀ hd l
  rw [Nat.card_eq_fintype_card] at h'
  rw [slots] at h
  exact ⟨P,by omega⟩

theorem outlineR
    (hu : ∃ i, G.gate j₀ = .unary i)
    (k : R (Y E V)) :
    ∃ P : Boundary.Outline (plateR G j₀ z₀ d k), P.verts.card ≤ 14 := by
  have full : (interior (plateR G j₀ z₀ d k)).Nonempty :=
    (thickR G j₀ z₀ d k).mono (interior_mono (convexHull_mono Set.subset_union_right))
  have ex : ∃ g : Slots (Along G j₀ z₀ k) → Point,
      plateR G j₀ z₀ d k = convexHull ℝ (Set.range g) := by
    unfold plateR seedsR
    rw [hinge_right]
    obtain ⟨h,eq,_⟩ := sparse_plate (sparseEnds (d.imax+1) (-(d.r^6))
      (fun l : Along G j₀ z₀ k => ((grid G j₀ z₀ d).face l.val k).tipR))
      (midpoint d.r (d.col k)) (lineR d.r (d.col k) (d.B k))
    exact ⟨h,eq⟩
  obtain ⟨g,hg⟩ := ex
  obtain ⟨P,h,_⟩ := Boundary.from_list g hg full
  have h' := along_bound G j₀ z₀ hu k
  rw [Nat.card_eq_fintype_card] at h'
  rw [slots] at h
  exact ⟨P,by omega⟩

end FreeNet.Distributed
