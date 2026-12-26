import FiniteDrawingData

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
variable (Z : Presents W D) (M : Motion D r)

include Z in
theorem inside (hp : p.on d) : p.home ∈ polygon D ⟨m,d⟩ := by
  rw [Z.shape]
  exact present hp

include Z in
theorem single_iff {P : Point} {l : Cuts.Id F} : single D P l ↔ C.Only P l := by
  simp only [single,Z.shape,Cuts.Only,Cuts.polygon,Set.mem_ofPred_eq]

include Z in
theorem at_four (hp : p.on d) : M.send ⟨m,d⟩ p.home 4 = W.net p :=
  (end_on_polygon Z M _ _ (present hp)).trans (target_mark W hp)

include Z in
theorem same_track {f : Cuts.Label F m} (hp : p.on d) (hq : p.on f)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 4) :
    M.send ⟨m,d⟩ p.home t = M.send ⟨m,f⟩ p.home t :=
  M.retains _ _ _ (Z.inside hp) (Z.inside hq)
    ((Z.at_four M hp).trans (Z.at_four M hq).symm) t ht

def read (M : Motion D r) (p : C.Mark m) (t : ℝ) := M.send ⟨m,p.label.choose⟩ p.home t

include Z in
theorem read_on (hp : p.on d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 4) :
    read M p t = M.send ⟨m,d⟩ p.home t :=
  Z.same_track M p.label.choose_spec hp ht

def toBloom (safe : A.Safe C (fun _ => π)) : Bloom W r where
  move := fun p => read M p
  continuous p := M.continuous _ _ (Z.inside p.label.choose_spec)
  start p := M.start _ _ (Z.inside p.label.choose_spec)
  finish p := Z.at_four M p.label.choose_spec
  rigid := by
    intro m p q d hp hq t ht
    rw [Z.read_on M hp ht,Z.read_on M hq ht]
    exact M.rigid _ _ (Z.inside hp) _ (Z.inside hq) t ht
  retains := by
    intro m n p q d e hp hq he h t ht
    have eq := (W.net_exact safe hp hq).mpr ⟨he,h⟩
    have f := (Z.at_four M hp).trans (eq.trans (Z.at_four M hq).symm)
    have i := Z.inside hq
    rw [← he] at f i
    rw [Z.read_on M hp ht,Z.read_on M hq ht,← he]
    exact M.retains _ _ _ (Z.inside hp) i f t ht
  safe := by
    intro m n p q t ht he
    cases r with
    | original =>
      exact M.safe _ _ _ (Z.inside p.label.choose_spec) _ (Z.inside q.label.choose_spec) t ht he
    | openFaces =>
      intro d e hp hq h k
      rw [Z.read_on M hp ht,Z.read_on M hq ht] at he
      exact M.safe _ _ _ (Z.inside hp) _ (Z.inside hq) t ht he
        (Z.single_iff.mpr h) (Z.single_iff.mpr k)

end Presents
end FiniteDrawing
