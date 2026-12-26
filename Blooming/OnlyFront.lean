import Pattern

noncomputable section
namespace SaddleShell
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
  {m : Option ι} {i : ι}

def Cuts.Only (C : Cuts F) (R : Point) (d : Cuts.Id F) :=
  ∀ e, C.Lies R e → e = d

def prolong (S : Set Point) (P : Point) : Prop :=
  ∀ Q ∈ S, ∃ t < (0:ℝ), mix3 P Q t ∈ S

theorem Model.inward {D : Set Point} (M : Model D μ) {P : Point}
    (hp : P ∈ cell M.K)
    (h : prolong M.front (M.physical P)) (j : Fin (M.n+1)) :
    0 < (M.K j).slack P.1 P.2.1 P.2.2 := by
  by_contra! bad
  have eq := (hp.2 j).antisymm bad
  let G := M.F.fan M.A j
  let R : Point := (G.X 0,G.Y 0,0)
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have hr : R ∈ cell M.K := ⟨h0,fun k => (G.inside k 0 h0).le⟩
  obtain ⟨t,ht,U,⟨hu,_⟩,he⟩ := h _ ⟨R,⟨hr,rfl⟩,rfl⟩
  rw [← M.affine] at he
  have e := M.physical_inj he
  rw [e] at hu
  have h1 := hu.2 j
  have h2 : 0 < (M.K j).slack R.1 R.2.1 R.2.2 := G.inside j 0 h0
  have a := mul_neg_of_neg_of_pos ht h2
  have b := congrArg ((1-t)*·) eq
  simp only [mix3,Side.slack] at h1 a b
  linarith

theorem Cuts.only_front (p : C.Mark (some i)) (hp : p.on .front)
    (h : prolong (F.panel (some i)).front p.home) :
    C.Only p.home ⟨some i,.front⟩ := by
  have e := (F.panel (some i)).inward p.exterior.1 h
  rintro ⟨_|j,l⟩ ⟨q,hq,he⟩
  · have h' := (F.contact_data q.exterior.1 p.exterior.1 he).2.1.2
    exact ((e _).ne' h').elim
  by_cases hne : j = i
  · subst j
    have ep : q.pos = p.pos := (F.panel (some i)).physical_inj he
    cases l with
    | front => rfl
    | rear => exact zero_ne_one (hp.2.symm.trans ((congrArg (fun u : Point => u.2.2) ep.symm).trans hq.2)) |>.elim
    | side k _ =>
      have h' := hq.1.2
      rw [ep] at h'
      exact ((e k).ne' h').elim
  exact (F.disjoint_cells hne q.exterior.1 p.exterior.1 he).elim
end SaddleShell
