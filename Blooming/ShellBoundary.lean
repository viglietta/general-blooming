import ShellBall

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} [Fintype ι] {H : Ports ι} {P Q : Point} {i : ι}

namespace Ports

theorem roof_eq_one {x : ℝ} :
    H.roof x = 1 ↔ ∀ i, x ∉ Ioo (H.a i) (H.b i) := by
  constructor
  · intro h i hi
    have he := H.roof_on_port (show x ∈ Icc (H.a i) (H.b i) from ⟨hi.1.le,hi.2.le⟩)
    linarith [H.tent_pos.mpr hi]
  · intro h
    apply le_antisymm _ (H.roof_ge x)
    by_contra! he
    obtain ⟨i,hi⟩ := H.roof_high he
    exact h i hi

theorem root_exterior (hp : P ∈ H.block none) :
    P ∈ H.exterior ↔ P.2.2 = 0 ∨ P.2.2 = 1 ∨ P.1 = 0 ∨ P.1 = 1 ∨
      P.2.1 = 0 ∨ (P.2.1 = 1 ∧ ∀ i, P.1 ∉ Ioo (H.a i) (H.b i)) := by
  have hbody : P ∈ H.body := by rw [H.cover]; exact mem_iUnion.mpr ⟨none,hp⟩
  have hy : P.2.1 ≤ 1 := hp.2.1.2
  have he : P.2.1 = H.roof P.1 ↔
      P.2.1 = 1 ∧ ∀ i, P.1 ∉ Ioo (H.a i) (H.b i) := by
    rw [← roof_eq_one]
    constructor
    · intro h
      constructor <;> linarith [H.roof_ge P.1]
    · rintro ⟨h,g⟩
      exact h.trans g.symm
  simp only [exterior,mem_ofPred_eq,hbody,true_and,he]
  tauto

theorem leaf_exterior (hp : P ∈ H.block (some i)) :
    P ∈ H.exterior ↔ P.2.2 = 0 ∨ P.2.2 = 1 ∨ P.2.1 = 1+H.tent i P.1 := by
  have hbody : P ∈ H.body := by rw [H.cover]; exact mem_iUnion.mpr ⟨some i,hp⟩
  have hx : P.1 ∈ Icc (H.a i) (H.b i) := hp.1
  have h0 := (H.left i).trans_le hx.1
  have h1 := hx.2.trans_lt (H.right i)
  have hy : 0 < P.2.1 := zero_lt_one.trans_le hp.2.1.1
  simp only [exterior,mem_ofPred_eq,hbody,true_and,H.roof_on_port hx,h0.ne',h1.ne,hy.ne']
  tauto

theorem exposed_seam (hp : P ∈ H.block (some i)) (hr : P ∈ H.block none) :
    P ∈ H.exterior ↔ P.2.2 = 0 ∨ P.2.2 = 1 ∨ P.1 = H.a i ∨ P.1 = H.b i := by
  have hy := (H.seam hp).mp hr
  have hx : P.1 ∈ Icc (H.a i) (H.b i) := hp.1
  have he : 1 = 1+H.tent i P.1 ↔ P.1 = H.a i ∨ P.1 = H.b i := by
    constructor
    · intro h
      by_contra! hn
      have hi := H.tent_pos.mpr
        (show H.a i < P.1 ∧ P.1 < H.b i from
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1),lt_of_le_of_ne hx.2 hn.2⟩)
      linarith
    · intro h
      have ht : H.tent i P.1 ≤ 0 := by
        by_contra! ht
        obtain ⟨ha,hb⟩ := H.tent_pos.mp ht
        rcases h with h|h <;> linarith
      linarith [H.tent_nonneg i P.1]
  rw [leaf_exterior hp,hy,he]

end Ports

namespace StarCharts
variable (F : StarCharts H)

theorem labelled_exterior {m : Option ι} (hp : P ∈ H.block m) :
    F.chart m P ∈ F.surface ↔ P ∈ H.exterior := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨Q,⟨hq,he⟩,hg⟩ := hn
    exact (F.identifies hq hp).mp hg ▸ he
  · exact fun h => mem_iUnion.mpr ⟨m,P,⟨hp,h⟩,rfl⟩

theorem seam_surface (hp : P ∈ H.block (some i)) (hr : P ∈ H.block none) :
    F.chart (some i) P ∈ F.surface ↔
      P.2.2 = 0 ∨ P.2.2 = 1 ∨ P.1 = H.a i ∨ P.1 = H.b i :=
  (F.labelled_exterior hp).trans (Ports.exposed_seam hp hr)

theorem no_hidden_join (h : P ∈ H.block (some i)) (hr : P ∈ H.block none)
    (hx : P.1 ∈ Ioo (H.a i) (H.b i)) (hz : P.2.2 ∈ Ioo (0:ℝ) 1) :
    F.chart (some i) P ∉ F.surface := by
  rw [F.seam_surface h hr]
  exact fun e => e.elim hz.1.ne' (fun e => e.elim hz.2.ne
    (fun e => e.elim hx.1.ne' hx.2.ne))

end StarCharts
end
end SaddleShell
