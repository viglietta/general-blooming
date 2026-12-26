import SolverChains

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology

variable {X : Type} [MetricSpace X]

def fiber (K : Set X) (t : X → ℝ) (a : ℝ) := {x | x ∈ K ∧ t x = a}
def slab (K : Set X) (t : X → ℝ) (I : Set ℝ) := {x | x ∈ K ∧ t x ∈ I}
noncomputable def part (K : Set X) (t : X → ℝ) (σ : ℝ → X) (a : ℝ) :=
  connectedComponentIn (fiber K t a) (σ a)
def sat (K : Set X) (t : X → ℝ) (I : Set ℝ) (σ : ℝ → X) :=
  {x | t x ∈ I ∧ x ∈ part K t σ (t x)}

def OpenFibers (K : Set X) (t : X → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ x ∈ fiber K t a, ∀ r : ℝ, 0 < r →
    ∀ᶠ b in 𝓝 a, ∃ y ∈ fiber K t b, Dist.dist y x < r

def Gap (K : Set X) (t : X → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ᶠ b in 𝓝 a,
    ∀ x ∈ fiber K t b, ∀ y ∈ fiber K t b, Dist.dist x y < r →
      y ∈ connectedComponentIn (fiber K t b) x

structure Regular (K : Set X) (t : X → ℝ) (I : Set ℝ) : Prop where
  comp : IsCompact K
  cont : ContinuousOn t K
  op : IsOpen I
  localOpen : OpenFibers K t I
  gap : Gap K t I

structure Section (K : Set X) (t : X → ℝ) (I : Set ℝ) (σ : ℝ → X) : Prop where
  cont : ContinuousOn σ I
  mem : ∀ a ∈ I, σ a ∈ fiber K t a

variable {K : Set X} {t : X → ℝ} {I : Set ℝ} {σ : ℝ → X} {a : ℝ} {x : X}

theorem part_sub (K : Set X) (t : X → ℝ) (σ : ℝ → X) (a : ℝ) :
    part K t σ a ⊆ fiber K t a := connectedComponentIn_subset _ _

theorem sat_sub (K : Set X) (t : X → ℝ) (I : Set ℝ) (σ : ℝ → X) :
    sat K t I σ ⊆ slab K t I :=
  fun _ hx => ⟨(part_sub _ _ _ _ hx.2).1,hx.1⟩

theorem part_sat (ha : a ∈ I) : part K t σ a ⊆ sat K t I σ := by
  intro x hx
  have e := (part_sub _ _ _ _ hx).2
  exact ⟨e.symm ▸ ha,by rwa [e]⟩

theorem Section.self (h : Section K t I σ) (ha : a ∈ I) : σ a ∈ sat K t I σ :=
  part_sat ha (mem_connectedComponentIn (h.mem a ha))

theorem Section.connected (h : Section K t I σ) (c : IsConnected I) :
    IsConnected (sat K t I σ) := by
  obtain ⟨a,ha⟩ := c.nonempty
  have base := h.self ha
  have img : σ '' I ⊆ sat K t I σ := image_subset_iff.mpr (fun _ hb => h.self hb)
  have center := (c.isPreconnected.image σ h.cont).subset_connectedComponentIn
    (mem_image_of_mem _ ha) img
  have all : sat K t I σ ⊆ connectedComponentIn (sat K t I σ) (σ a) := by
    intro x hx
    rw [connectedComponentIn_eq (center (mem_image_of_mem _ hx.1))]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (h.mem _ hx.1)) (part_sat hx.1) hx.2
  exact ⟨⟨_,base⟩,by
    have eq := Subset.antisymm all (connectedComponentIn_subset _ _)
    exact eq.symm ▸ (isPreconnected_connectedComponentIn
      (x:=σ a) (F:=sat K t I σ))⟩

theorem Regular.near (h : Regular K t I) (s : Section K t I σ) (ha : a ∈ I)
    (hx : x ∈ part K t σ a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ b in 𝓝 a, ∀ y ∈ fiber K t b,
      Dist.dist y x < r → y ∈ part K t σ b := by
  obtain ⟨r,hr,gap⟩ := h.gap a ha
  let δ := r / 4
  have pos : 0 < δ := by unfold δ; linarith
  let good := {z : X | ∀ᶠ b in 𝓝 a, ∀ y ∈ fiber K t b, Dist.dist y z < δ → y ∈ part K t σ b}
  have first : σ a ∈ good := by
    have lim := s.cont.continuousAt (h.op.mem_nhds ha)
    filter_upwards [h.op.mem_nhds ha,gap,lim (Metric.ball_mem_nhds _ pos)] with b hb g close
    intro y hy d
    apply g _ (s.mem _ hb) y hy
    have d' : Dist.dist (σ b) (σ a) < δ := close
    have := dist_triangle_right (σ b) y (σ a)
    unfold δ at *
    linarith
  have step (u) (hu : u ∈ fiber K t a) (v) (_ : v ∈ fiber K t a)
      (d : Dist.dist u v < δ) (old : u ∈ good) : v ∈ good := by
    filter_upwards [old,gap,h.localOpen a ha u hu δ pos] with b ih g approx
    obtain ⟨z,hz,dz⟩ := approx
    intro y hy dy
    unfold part
    rw [connectedComponentIn_eq (ih z hz dz)]
    apply g z hz y hy
    have := dist_triangle z u v
    have := dist_triangle_right z y v
    unfold δ at *
    linarith
  have chain := steps_of_preconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (s.mem _ ha)) hx δ pos
  exact ⟨δ,pos,chain.invariant (U:=good) step first⟩

#print axioms Section.connected
#print axioms Regular.near
end FiniteDrawing.FiniteZero.Sweep
