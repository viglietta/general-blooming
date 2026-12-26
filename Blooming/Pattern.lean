import EndConnection

noncomputable section
namespace FreeNet
open SaddleShell Real Set EndShift

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}

def startAngle (G : Network E V) (a : E → Bool) := incl (advance (G.start a))

structure Pattern (G : Network E V) (j₀ : V) (a : E → Bool) where
  H : Ports (Pin E V)
  μ : ℝ
  far : 100*μ < (rho E V)^47
  panel : ∀ m, Model (H.block m) μ
  root : Pin E V → Fin ((panel none).n+1)
  blade : ∀ i, Fin ((panel (some i)).n+1)
  rootRef : ∀ i u p, (panel none).outline.edge (root i) u p = H.attach i u p
  leafRef : ∀ i u p, (panel (some i)).outline.edge (blade i) u p = H.attach i u p
  joins : ∀ i, Connection (panel none) (panel (some i)) (root i) (blade i)
    (startAngle G a i) (axisFrame i).basis
  frontEq : ∀ i, (panel (some i)).front = front G j₀ ((rig E V).angles (G.start a)) i
  bridge : Fin ((panel none).n+1)
  bridgeBasis : ∀ P, (landing E V).basis ((panel none).E.f P) =
    bridgeCoordinates ((panel none).K bridge) P
  offset : ((panel none).K bridge).shift ∈ Icc (μ^10) ((1+μ^4)*μ^10)
  others : ∀ j, j ≠ bridge → (∀ i, root i ≠ j) →
    ((panel none).K j).shift ∈ Icc ((1-μ^4)*μ^10) (μ^10)
  positive : ∀ i j, blade i ≠ j → 0 < ((panel (some i)).K j).shift

namespace Pattern
variable (P : Pattern G j₀ a) (hs : ∀ j, (G.gate j).simple) (ha : G.legal a)

def family : Family P.H P.μ where
  panel := P.panel
  root := P.root
  blade := P.blade
  rootRef := P.rootRef
  leafRef := P.leafRef
  φ := startAngle G a
  angle := chart_incl G j₀ (G.core_clear j₀ (G.ready_core (G.initial ha)))
  corners i := (P.joins i).corners
    (chart_incl G j₀ (G.core_clear j₀ (G.ready_core (G.initial ha))) i) (axisFrame i).rigid
  droot i := neg_eq_iff_eq_neg.mpr (P.joins i).root
  dleaf i := neg_eq_iff_eq_neg.mpr (P.joins i).leaf
  proj i v := firstTwo ((axisFrame i).basis v)
  rootBasis i := (P.joins i).base
  leafBasis i := (P.joins i).blade
  η := (rho E V)^47
  far := P.far
  clearance := by
    intro i j ne X hx Y hy
    rw [P.frontEq] at hx hy
    exact (endpoints G j₀ hs ha).1.2 i j ne X hx Y hy

include ha hs in
theorem inward (i : Pin E V) :
    ((P.panel none).K (P.root i)).shift < 0 := by
  have h := ((P.family hs ha).dx_bounds i).1
  rw [Family.dx,← Family.droot] at h
  have q : 0 ≤ 4/5*(P.μ^10)^2 := by positivity
  exact neg_pos.mp (lt_of_le_of_lt q h)

theorem bridge_pos : 0 < ((P.panel none).K P.bridge).shift :=
  lt_of_lt_of_le (pow_pos (P.panel none).F.small.1 10) P.offset.1

def cuts : Cuts (P.family hs ha) where
  bridge := P.bridge
  legal := by
    rintro ⟨i,hi⟩
    change P.root i = P.bridge at hi
    have h := P.inward hs ha i
    rw [hi] at h
    exact h.not_ge P.bridge_pos.le
  outward := by
    intro m j h
    cases m with
    | some i => exact P.positive i j h
    | none =>
      change Fin ((P.panel none).n+1) at j
      by_cases eq : j = P.bridge
      · subst j; exact P.bridge_pos
      have h4 := quarter_power (P.panel none).F.small
      have h0 := (P.panel none).F.small.1
      exact lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-P.μ^4) (pow_pos h0 10))
        (P.others j eq (fun i he => h ⟨i,he⟩)).1
  maximum := by
    intro j
    change Fin ((P.panel none).n+1) at j
    change ((P.panel none).K j).shift ≤ ((P.panel none).K P.bridge).shift
    by_cases eq : j = P.bridge
    · subst j; exact le_rfl
    by_cases he : ∃ i, P.root i = j
    · obtain ⟨i,rfl⟩ := he
      exact (P.inward hs ha i).le.trans P.bridge_pos.le
    exact (P.others j eq (fun i h => he ⟨i,h⟩)).2.trans P.offset.1

theorem attachment : Attach (P.cuts hs ha) where
  root := P.bridgeBasis
  offset := P.offset
  others j hj h := P.others j hj (by
    rintro i rfl
    exact (P.inward hs ha i).not_ge h.le)

theorem fit : Fitted G j₀ a (P.cuts hs ha) where
  phase := rfl
  fronts := P.frontEq
  sectionEq _ _ := rfl
  gap := rfl
  bridge := by
    rintro Q ⟨x,y,h,e⟩
    have h0 := h.2
    change ((P.panel none).K P.bridge).slack x y 0 = 0 at h0
    have eq : ((landing E V).basis Q).1 = 0 := by
      rw [e]
      change ((landing E V).basis ((P.panel none).E.f (x,y,0))).1 = _
      rw [P.bridgeBasis]
      simp only [bridgeCoordinates,excess]
      unfold Side.slack at h0
      linarith
    rw [landing,SaddleKin.dock_dist,div_eq_zero_iff] at eq
    exact (sub_eq_zero.mp (eq.resolve_right (by positivity))).symm

end Pattern

namespace Program
open Source.Marked
variable {n : ℕ} (I : SingleCut.Instance n)

def assemble (P : Pattern (net I) (selector I) (start I)) : Build I where
  H := P.H
  μ := P.μ
  F := P.family (gates I) (initial I)
  C := P.cuts (gates I) (initial I)
  fit := P.fit (gates I) (initial I)
  attachment := P.attachment (gates I) (initial I)

#print axioms FreeNet.Program.assemble
end Program
end FreeNet
