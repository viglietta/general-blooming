import SolverSampleClipOrder

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck

namespace Order
variable {m : ℕ} (d : Side) (u : Fin m → Pt)
    {a b i : Fin m} {L R : Set Pt}

theorem collinear {p q x y z : Pt}
    (hx : x ∈ convexHull ℝ ({p,q} : Set Pt))
    (hy : y ∈ convexHull ℝ ({p,q} : Set Pt))
    (hz : z ∈ convexHull ℝ ({p,q} : Set Pt)) :
    det d (SaddleKin.point x) (SaddleKin.point y) (SaddleKin.point z) = 0 := by
  rw [convexHull_pair] at hx hy hz
  obtain ⟨a,b,_,_,ab,rfl⟩ := hx
  obtain ⟨c,e,_,_,ce,rfl⟩ := hy
  obtain ⟨f,g,_,_,fg,rfl⟩ := hz
  rw [show a = 1-b by linarith only [ab],show c = 1-e by linarith only [ce],
    show f = 1-g by linarith only [fg]]
  cases d <;> simp only [det,Side.base,projected,SaddleKin.cross,SaddleKin.sub,SaddleKin.point,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem two_only (h : strict d u) (l : a < b)
    (z : turn d u a b (u i) = 0) : i = a ∨ i = b := by
  rcases lt_trichotomy i a with e|e|e
  · exact ((outward d u h l (.inl e)).ne z).elim
  · exact .inl e
  rcases lt_trichotomy i b with k|k|k
  · exact ((inward d u h e k).ne' z).elim
  · exact .inr k
  exact ((outward d u h l (.inr k)).ne z).elim

structure Marks (u : Fin m → Pt) (old small : Set Pt) : Prop where
  pair : ∃ a b, a < b ∧ small = {u a,u b}
  prior : ∃ p q, old = {p,q}
  stays : small ⊆ convexHull ℝ old

variable {Y : Type} {old : Set Pt} {links short : Y → Set Pt}

theorem covered (h : strict d u) (pins : Marks u L R)
    {V : Set Pt} (labels : V ⊆ Set.range u) : ∀ z ∈ V, z ∈ convexHull ℝ L → z ∈ R := by
  intro z hz y
  obtain ⟨i,rfl⟩ := labels hz
  obtain ⟨a,b,lt,eq⟩ := pins.pair
  obtain ⟨p,q,r⟩ := pins.prior
  have w := pins.stays
  rw [eq,r] at w
  rw [r] at y
  have g : turn d u a b (u i) = 0 := collinear d (w (.inl rfl)) (w (.inr rfl)) y
  rcases two_only d u h lt g with l|l
  · rw [l,eq]; exact .inl rfl
  rw [l,eq]; exact .inr rfl

def mesh (h : strict d u) (faces : Set Face)
    (cap : ∀ i, u i ∈ convexHull ℝ old)
    (labels : ∀ f ∈ faces, vertices f ⊆ Set.range u)
    (pins : ∀ j, Marks u (links j) (short j))
    (cuts : ∀ f ∈ faces, ∀ g ∈ faces, f = g ∨
      Arc u (vertices f) (vertices g) ∨ Arc u (vertices g) (vertices f)) :
    Mesh old links short where
  triangles := faces
  stays f t := by
    intro z hz
    obtain ⟨i,rfl⟩ := labels f t hz
    exact cap i
  ends f t j := covered d u h (pins j) (labels f t)
  splits f t g e := by
    rcases cuts f t g e with l|l|l
    · exact .inl l
    · exact .inr (.inl (divide d u h l))
    exact .inr (.inr (divide d u h l))

#print axioms mesh
end Order
end TriangleTree.Book.Clear
