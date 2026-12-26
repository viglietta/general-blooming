import FiniteDrawingPull

noncomputable section
namespace FiniteDrawing
open SaddleShell
open scoped Classical
open Real
variable {ι : Type} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    {A : Axes F} {W : Docking A C} {D : Data (Cuts.Id F)}
    {m n : Option ι} {p : C.Mark m} {q : C.Mark n} {d : Cuts.Label F m} {e : Cuts.Label F n}
    {r : ContactPolicy}

namespace Presents
variable (Z : Presents W D) (M : Bloom W r)

def write (l : Cuts.Id F) (P : Point) : ℝ → Point :=
  if h : C.Lies P l then M.move h.choose else fun _ => 0

theorem project {P : Point} {l : Cuts.Id F} (h : C.Lies P l) :
    write M l P = M.move h.choose := dite_eq_left h

theorem home {P : Point} {l : Cuts.Id F} (h : C.Lies P l) :
    h.choose.home = P := h.choose_spec.2

theorem final {P : Point} {l : Cuts.Id F} (h : C.Lies P l) :
    write M l P 4 = target W l P := by
  rw [project M h,M.finish,target,dite_eq_left h]

include Z in
theorem lies {P : Point} {l : Cuts.Id F} (h : P ∈ polygon D l) : C.Lies P l := by
  rw [Z.shape] at h
  exact h

def ofBloom (safe : A.Safe C (fun _ => π)) : Motion D r where
  send := write M
  continuous := by
    intro l P hp
    rw [project M (Z.lies hp)]
    exact M.continuous _
  start := by
    intro l P hp
    rw [project M (Z.lies hp),M.start,home (Z.lies hp)]
  finish l v hv := (final M (corners Z hv)).trans (Z.sample l v hv)
  rigid := by
    intro l P hp Q hq t ht
    have h := Z.lies hp
    have k := Z.lies hq
    rw [project M h,project M k,M.rigid h.choose_spec.1 k.choose_spec.1 t ht,home h,home k]
  retains := by
    intro l b P hp hq hf t ht
    have h := Z.lies hp
    have k := Z.lies hq
    rw [project M h,project M k,M.finish,M.finish] at hf
    obtain ⟨a,c⟩ := (W.net_exact safe h.choose_spec.1 k.choose_spec.1).mp hf
    rw [project M h,project M k]
    exact M.retains _ _ _ _ h.choose_spec.1 k.choose_spec.1 a c t ht
  safe := by
    intro l b P hp Q hq t ht e
    have h := Z.lies hp
    have k := Z.lies hq
    rw [project M h,project M k] at e
    have ok := M.safe _ _ t ht e
    cases r with
    | original => exact (home h).symm.trans (ok.trans (home k))
    | openFaces =>
      intro p q
      apply ok l.2 b.2 h.choose_spec.1 k.choose_spec.1
      · rw [home h]; exact Z.single_iff.mp p
      · rw [home k]; exact Z.single_iff.mp q

include Z in
theorem correct (safe : A.Safe C (fun _ => π)) (r : ContactPolicy) :
    Nonempty (Motion D r) ↔ Nonempty (Bloom W r) :=
  ⟨fun ⟨a⟩ => ⟨Z.toBloom a safe⟩,fun ⟨b⟩ => ⟨Z.ofBloom b safe⟩⟩

#print axioms correct
end Presents
end FiniteDrawing
