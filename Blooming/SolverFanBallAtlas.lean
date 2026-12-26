import ShellBall

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

structure Atlas (ι : Type) (D : Set Point) where
  dom : ι → Set Point
  piece : ι → Point → Point
  closed : ∀ i, IsClosed (dom i)
  cover : D = ⋃ i, dom i
  regular : ∀ i, ContinuousOn (piece i) (dom i)
  exact_contact : ∀ i j p q, p ∈ dom i → q ∈ dom j → (piece i p = piece j q ↔ p = q)

namespace Atlas
variable {ι : Type} {D : Set Point} (A : Atlas ι D) {i : ι} {p : Point}

theorem owns (h : p ∈ D) : ∃ i, p ∈ A.dom i := mem_iUnion.mp (A.cover ▸ h)

theorem within (h : p ∈ A.dom i) : p ∈ D := by
  rw [A.cover]
  exact mem_iUnion.mpr ⟨i,h⟩

def fit (p : Point) :=
  if h : p ∈ D then A.piece (A.owns h).choose p else 0

theorem at_dom (h : p ∈ A.dom i) : A.fit p = A.piece i p := by
  rw [fit,dite_eq_left (A.within h)]
  exact (A.exact_contact _ _ _ _ (A.owns (A.within h)).choose_spec h).mpr rfl

theorem cont [Finite ι] : ContinuousOn A.fit D := by
  suffices h : ContinuousOn A.fit (⋃ i, A.dom i) from h.mono A.cover.subset
  apply (locallyFinite_of_finite A.dom).continuousOn_iUnion A.closed
  exact fun i => (A.regular i).congr fun _ h => A.at_dom h

theorem inj : InjOn A.fit D := by
  intro p h q k e
  obtain ⟨i,x⟩ := A.owns h
  obtain ⟨j,y⟩ := A.owns k
  rw [A.at_dom x,A.at_dom y] at e
  exact (A.exact_contact _ _ _ _ x y).mp e

theorem full : A.fit '' D = ⋃ i, A.piece i '' A.dom i := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨i,k⟩ := A.owns h
    exact ⟨i,p,k,(A.at_dom k).symm⟩
  rintro ⟨i,p,h,rfl⟩
  exact ⟨p,A.within h,A.at_dom h⟩

theorem trace {E : Set Point} {W : ι → Set Point} (h : E ⊆ D)
    (e : ∀ i, A.dom i ∩ E = W i) :
    A.fit '' E = ⋃ i, A.piece i '' W i := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨p,s,rfl⟩
    obtain ⟨i,k⟩ := A.owns (h s)
    exact ⟨i,p,(e i) ▸ (show p ∈ A.dom i ∩ E from ⟨k,s⟩),(A.at_dom k).symm⟩
  rintro ⟨i,p,s,rfl⟩
  rw [← e] at s
  exact ⟨p,s.2,A.at_dom s.1⟩

#print axioms cont
#print axioms inj
#print axioms trace
end Atlas
end TriangleTree.Book.Jacket
