import ShellDomain

namespace SaddleShell
noncomputable section
open Set Topology

variable {ι : Type*} {H : Ports ι}

structure StarCharts (H : Ports ι) where
  chart : Option ι → Point → Point
  continuous : ∀ m, ContinuousOn (chart m) (H.block m)
  injective : ∀ m, InjOn (chart m) (H.block m)
  seam : ∀ i P, P ∈ H.block (some i) → P.2.1 = 1 → chart (some i) P = chart none P
  μ : ℝ
  η : ℝ
  small : μ ∈ Ioo (0:ℝ) (1/100)
  far : 100*μ < η
  front : ι → Set Point
  clearance : ∀ i j, i ≠ j → ∀ A ∈ front i, ∀ B ∈ front j, η^2 ≤ sqDist A B
  tube : ∀ i P, P ∈ H.block (some i) →
    ∃ A ∈ front i, sqDist (chart (some i) P) A ≤ (20*radius μ)^2
  t : ℝ
  T : ι → ℝ
  φ : ι → ℝ
  ht : 0 < t
  hT : ∀ i, 0 < T i
  angle : ∀ i, φ i ∈ Icc (4*Real.pi/9) (5*Real.pi/9)
  proj : ι → Point → ℝ × ℝ
  root_side : ∀ i P, P ∈ H.block none →
    ∃ r, P.2.2 * inset (φ i) t (T i) ≤ r ∧ proj i (chart none P) = (r,P.2.2*t)
  leaf_side : ∀ i P, P ∈ H.block (some i) →
    ∃ u, P.2.2 * inset (φ i) (T i) t ≤ u ∧
      (u = P.2.2 * inset (φ i) (T i) t → P.2.1 = 1) ∧
      proj i (chart (some i) P) = inLeaf (φ i) u (P.2.2*T i)

namespace StarCharts
variable (F : StarCharts H) {m n : Option ι} {i j : ι} {P Q : Point}

theorem adjacent (hp : P ∈ H.block none) (hq : Q ∈ H.block (some i))
    (he : F.chart none P = F.chart (some i) Q) : P = Q ∧ Q.2.1 = 1 := by
  obtain ⟨r,hr,h1⟩ := F.root_side i P hp
  obtain ⟨u,hu,h2,h3⟩ := F.leaf_side i Q hq
  rw [he,h3] at h1
  have h := cell_contact (miter (F.angle i) F.t (F.T i)) F.ht (F.hT i) hr hu h1.symm
  have hy := h2 h.2.1
  have hq' := (H.seam hq).mpr hy
  exact ⟨F.injective none hp hq' (he.trans (F.seam i Q hq hy)),hy⟩

theorem separate (hp : P ∈ H.block (some i)) (hq : Q ∈ H.block (some j))
    (hne : i ≠ j) : F.chart (some i) P ≠ F.chart (some j) Q := by
  obtain ⟨A,hA,hu⟩ := F.tube i P hp
  obtain ⟨B,hB,hv⟩ := F.tube j Q hq
  exact leaf_tubes F.small F.far (F.clearance i j hne A hA B hB) hu hv

theorem identifies (hp : P ∈ H.block m) (hq : Q ∈ H.block n) :
    F.chart m P = F.chart n Q ↔ P = Q := by
  constructor
  · intro he
    cases m <;> cases n
    · exact F.injective none hp hq he
    · exact (F.adjacent hp hq he).1
    · exact (F.adjacent hq hp he.symm).1.symm
    · rename_i i j
      by_cases h : i = j
      · subst j; exact F.injective (some i) hp hq he
      exact (F.separate hp hq h he).elim
  · rintro rfl
    cases m <;> cases n
    · rfl
    · exact (F.seam _ P hq ((H.seam hq).mp hp)).symm
    · exact F.seam _ P hp ((H.seam hp).mp hq)
    · rename_i i j
      have he : i = j := H.unique_port (x := P.1) hp.1 hq.1
      rw [he]

theorem common (hp : P ∈ H.block m) (hq : Q ∈ H.block n)
    (hmn : m ≠ n) (he : F.chart m P = F.chart n Q) :
    P = Q ∧ P.2.1 = 1 ∧ (m = none ∨ n = none) := by
  have h := (F.identifies hp hq).mp he
  subst Q
  cases m <;> cases n
  · contradiction
  · exact ⟨rfl,(H.seam hq).mp hp,.inl rfl⟩
  · exact ⟨rfl,(H.seam hp).mp hq,.inr rfl⟩
  · exact (hmn (congrArg some (H.unique_port (x := P.1) hp.1 hq.1))).elim

variable [Fintype ι]

theorem has_block (hp : P ∈ H.body) : ∃ m, P ∈ H.block m :=
  mem_iUnion.mp (H.cover ▸ hp : P ∈ ⋃ m, H.block m)

open Classical in
def glue (P : Point) : Point :=
  if h : P ∈ H.body then F.chart (Classical.choose (has_block h)) P else 0

theorem glue_eq (hp : P ∈ H.block m) : F.glue P = F.chart m P := by
  have hh : P ∈ H.body := by rw [H.cover]; exact mem_iUnion.mpr ⟨m,hp⟩
  rw [glue,dite_eq_left hh]
  exact (F.identifies (Classical.choose_spec (has_block hh)) hp).mpr rfl

theorem glue_continuous : ContinuousOn F.glue H.body := by
  rw [H.cover]
  apply (locallyFinite_of_finite H.block).continuousOn_iUnion H.closed_block
  exact fun m => (F.continuous m).congr fun _ hp => F.glue_eq hp

theorem glue_injective : InjOn F.glue H.body := by
  intro P hp Q hq he
  obtain ⟨m,hm⟩ := has_block hp
  obtain ⟨n,hn⟩ := has_block hq
  rw [F.glue_eq hm,F.glue_eq hn] at he
  exact (F.identifies hm hn).mp he

def solid := ⋃ m, F.chart m '' H.block m

def surface := ⋃ m, F.chart m '' (H.block m ∩ H.exterior)

theorem glue_body : F.glue '' H.body = F.solid := by
  ext R
  rw [solid,mem_iUnion]
  constructor
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨m,hm⟩ := has_block hp
    exact ⟨m,P,hm,(F.glue_eq hm).symm⟩
  · rintro ⟨m,P,hm,rfl⟩
    exact ⟨P,by rw [H.cover]; exact mem_iUnion.mpr ⟨m,hm⟩, F.glue_eq hm⟩

theorem glue_exterior : F.glue '' H.exterior = F.surface := by
  ext R
  rw [surface,mem_iUnion]
  constructor
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨m,hm⟩ := has_block hp.1
    exact ⟨m,P,⟨hm,hp⟩,(F.glue_eq hm).symm⟩
  · rintro ⟨m,P,⟨hm,hp⟩,rfl⟩
    exact ⟨P,hp,F.glue_eq hm⟩

def realize := F.glue ∘ H.warp

theorem continuous_realize : ContinuousOn F.realize box3 := by
  apply F.glue_continuous.comp H.warp_continuous.continuousOn
  intro P hp
  rw [← H.warp_box]
  exact ⟨P,hp,rfl⟩

theorem injective_realize : InjOn F.realize box3 := by
  intro P hp Q hq he
  apply H.warp_injective
  apply F.glue_injective _ _ he <;> rw [← H.warp_box]
  · exact ⟨P,hp,rfl⟩
  · exact ⟨Q,hq,rfl⟩

theorem image_box : F.realize '' box3 = F.solid := by
  rw [realize,Set.image_comp,H.warp_box,F.glue_body]

theorem image_surface : F.realize '' boxSurface = F.surface := by
  rw [realize,Set.image_comp,H.warp_surface,F.glue_exterior]

end StarCharts
end
end SaddleShell
