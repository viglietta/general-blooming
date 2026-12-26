import FiniteDrawingRows
import ClosedBloom

namespace FiniteDrawing
open SaddleShell
open scoped Classical
variable {ι : Type} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} (W : Docking A C)

theorem row_size (d : Cuts.Id F) : (rows W d).card ≤ 2*((F.panel d.1).n + 1) + 4 := by
  apply Finset.card_image_le.trans
  rcases d with ⟨m,l⟩
  cases l with
  | front => exact (base_cost (F:=F) (m:=m) 0).trans (Nat.le_add_right _ _)
  | rear => exact (base_cost (F:=F) (m:=m) 1).trans (Nat.le_add_right _ _)
  | side j h =>
    let M := F.panel m
    let a : Finset Point := {M.mark j 1 1}
    let b := insert (M.mark j 1 0) a
    let c := insert (M.mark j 0 1) b
    have u : a.card = 1 := Finset.card_singleton _
    have v : b.card ≤ a.card + 1 := Finset.card_insert_le _ _
    have w : c.card ≤ b.card + 1 := Finset.card_insert_le _ _
    exact (Finset.card_insert_le _ c).trans (by omega)

theorem label_size [Fintype ι] (k : ℕ) (lim : ∀ m, (F.panel m).n + 1 ≤ k) :
    Nat.card (Cuts.Id F) ≤ (Fintype.card ι+1)*(k+2) := by
  let label (m) : Cuts.Label F m → Option (Option (Fin k))
    | .front => none
    | .rear => some none
    | .side j _ => some (some (Fin.castLE (lim m) j))
  let f : Cuts.Id F → Option ι × Option (Option (Fin k)) := fun d => (d.1,label d.1 d.2)
  have inj : Function.Injective f := by
    rintro ⟨m,d⟩ ⟨n,e⟩ h
    have eq : m = n := congrArg Prod.fst h
    subst n
    have he : label m d = label m e := congrArg Prod.snd h
    cases d <;> cases e <;> simp [label] at he ⊢
    exact he
  have h := Nat.card_le_card_of_injective f inj
  simpa [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_option] using h

end FiniteDrawing

namespace FreeNet
open SaddlePolygon SaddlePolygon.Ortho BitGrid
open SaddleShell (Cuts)
open FiniteDrawing
variable {E V : Type} [Fintype E] [Fintype V]
    (G : Network E V) (j₀ : V) {a : E → Bool} (ha : G.legal a)

theorem side_count (m : Option (Pin E V)) :
    ((builtPattern G j₀ ha).panel m).n + 1 ≤ 6*count E V + 4 := by
  cases m with
  | none =>
    change (basePoly E V).n (baseStart none) + 1 ≤ _
    rw [sides,pin_count]
    omega
  | some i =>
    let P := outlines G j₀ i
    change (bladePoly G j₀ i P).n (leafStart G j₀ i P) + 1 ≤ _
    rw [Boundary.Outline.size,bladePoly,Chart.size]
    simpa [Boundary.Outline.Vertex] using outline_size G j₀ i P

namespace Program
open Source.Marked
variable {n : ℕ} (I : SingleCut.Instance n)

def capacity (t : ℕ) := (t+1)*(6*t+4+2)
def samples (t : ℕ) := 2*(6*t+4)+4
def span (I : SingleCut.Instance n) := count (Edges I) (Gates I)

theorem faces : Nat.card (Cuts.Id (construct I).F) ≤ capacity (span I) := by
  have h := label_size (F:=(construct I).F) (6*span I+4) (side_count (net I) (selector I) (initial I))
  rw [pin_count] at h
  exact h

theorem row_bound (d : Cuts.Id (construct I).F) :
    (rows (construct I).W d).card ≤ samples (span I) :=
  (row_size _ d).trans (Nat.add_le_add (Nat.mul_le_mul_left 2
    (side_count (net I) (selector I) (initial I) d.1)) (le_refl 4))

theorem capacity_poly : Complexity.PolynomialBound capacity := by
  have c := Complexity.PolynomialBound.constant
  have i := Complexity.PolynomialBound.identity
  exact (i.add (c 1)).mul ((((c 6).mul i).add (c 4)).add (c 2))

theorem samples_poly : Complexity.PolynomialBound samples := by
  have c := Complexity.PolynomialBound.constant
  exact ((c 2).mul (((c 6).mul Complexity.PolynomialBound.identity).add (c 4))).add (c 4)

end Program
end FreeNet
