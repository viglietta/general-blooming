import ExtractTrace

noncomputable section
namespace SmallLock.Extraction
open ContinuousBlooming.Drawings.Integer
open SaddleShell SaddleShell.ActualFaces FiniteDrawing

variable {α : Type} {D : Data α} {f g : α} {p q r z : Point} {i j m : ℝ}

def Corners (D : Data α) (f : α) (p q r : Point) : Prop :=
  ∀ w ∈ D f, w.1 = p ∨ w.1 = q ∨ w.1 = r

theorem Corners.inside (h : Corners D f p q r) (shape : Gate.Surface D)
    (hz : z ∈ polygon D f)
    (force : ∀ T, ProperFace (polygon D f) T → z ∈ T → p ∈ T ∧ q ∈ T ∧ r ∈ T) :
    FaceInterior D f z := by
  have strict : ∀ T, ProperFace (polygon D f) T → z ∉ T := by
    intro T face hT
    obtain ⟨hp,hq,hr⟩ := force T face hT
    apply face.1.2
    refine convexHull_min ?_ face.2.1
    rintro _ ⟨w,hw,rfl⟩
    rcases h w hw with h | h | h
    · rwa [h]
    · rwa [h]
    · rwa [h]
  refine ⟨hz,?_,strict⟩
  intro g hg
  by_contra hgf
  exact strict _ (shape.exactJoint f g (Ne.symm hgf)).1 ⟨hz,hg⟩

theorem Corners.tip (h : Corners D f p q r) (shape : Gate.Surface D)
    (hp : p ∈ polygon D f) (hq : q ∈ polygon D f) (hr : r ∈ polygon D f)
    (hi : i ∈ Set.Ioo (0:ℝ) 1) (hj : j ∈ Set.Ioo (0:ℝ) 1) :
    FaceInterior D f (mix3 (mix3 p q i) r j) := by
  apply h.inside shape (in_mix (in_mix hp hq hi) hr hj)
  intro T face hz
  obtain ⟨ha,hb⟩ := face.2.2 _ (in_mix hp hq hi) _ hr _ hj hz
  obtain ⟨hc,hd⟩ := face.2.2 _ hp _ hq _ hi ha
  exact ⟨hc,hd,hb⟩

theorem Corners.mid (h : Corners D f p q r) (shape : Gate.Surface D)
    (hp : p ∈ polygon D f) (hq : q ∈ polygon D f) (hr : r ∈ polygon D f)
    (hi : i ∈ Set.Ioo (0:ℝ) 1) (hj : j ∈ Set.Ioo (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    FaceInterior D f (mix3 (mix3 p q i) (mix3 p r j) m) := by
  apply h.inside shape (in_mix (in_mix hp hq hi) (in_mix hp hr hj) hm)
  intro T face hz
  obtain ⟨ha,hb⟩ := face.2.2 _ (in_mix hp hq hi) _ (in_mix hp hr hj) _ hm hz
  obtain ⟨hc,hd⟩ := face.2.2 _ hp _ hq _ hi ha
  exact ⟨hc,hd,(face.2.2 _ hp _ hr _ hj hb).2⟩

end SmallLock.Extraction
