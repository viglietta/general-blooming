import Unshared
import ShellCrease

noncomputable section
namespace SaddleShell
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
    {A : Axes F} {W : Docking A C}

inductive ContactPolicy
  | original
  | openFaces

def allowed (rule : ContactPolicy) {m n} (p : C.Mark m) (q : C.Mark n) : Prop :=
  match rule with
  | .original => p.home = q.home
  | .openFaces => ∀ (d : Cuts.Label F m) (e : Cuts.Label F n), p.on d → q.on e →
    C.Only p.home ⟨m,d⟩ → C.Only q.home ⟨n,e⟩ → (⟨m,d⟩ : Cuts.Id F) = ⟨n,e⟩

structure Bloom (W : Docking A C) (rule : ContactPolicy) where
  move : ∀ {m}, C.Mark m → ℝ → Point
  continuous : ∀ {m} (p : C.Mark m), Continuous (move p)
  start : ∀ {m} (p : C.Mark m), move p 0 = p.home
  finish : ∀ {m} (p : C.Mark m), move p 4 = W.net p
  rigid : ∀ {m} {p q : C.Mark m} {l : Cuts.Label F m}, p.on l → q.on l →
    ∀ t ∈ Icc (0:ℝ) 4, sqDist (move p t) (move q t) = sqDist p.home q.home
  retains : ∀ {m n} (p : C.Mark m) (q : C.Mark n) (d : Cuts.Label F m) (e : Cuts.Label F n),
    p.on d → q.on e → p.home = q.home → C.SameCopy p.home ⟨m,d⟩ ⟨n,e⟩ →
    ∀ t ∈ Icc (0:ℝ) 4, move p t = move q t
  safe : ∀ {m n} (p : C.Mark m) (q : C.Mark n), ∀ t ∈ Icc (0:ℝ) 4,
    move p t = move q t → allowed rule p q

def Motion.for_rule (M : Motion W) (rule : ContactPolicy) : Bloom W rule where
  move := M.move
  continuous := M.continuous
  start := M.start
  finish := M.finish
  rigid := M.rigid
  retains p q _ _ hp hq e h t ht := by
    rcases ht.1.eq_or_lt with h0|h0
    · subst t; rw [M.start,M.start]; exact e
    exact (M.exact_contact ⟨h0,ht.2⟩ hp hq).mpr ⟨e,h⟩
  safe p q t ht e := by
    have h := M.safe p q t ht e
    cases rule with
    | original => exact h
    | openFaces =>
      intro d l hp hq H₁ _
      exact (H₁ _ ⟨q,hq,h.symm⟩).symm

def Bloom.fronts {rule} (M : Bloom W rule) : FreeNet.FrontMotion W where
  move := M.move
  continuous := M.continuous
  start := M.start
  finish := M.finish
  rigid hp hq := M.rigid hp hq
  retains p q hp hq eq := by
    apply M.retains p q .front .front hp hq eq
    exact ((Cuts.opened_iff hp hq).mp
      ((p.stationary (.inl hp.1)).trans (eq.trans (q.stationary (.inl hq.1)).symm))).2

end SaddleShell

namespace FreeNet.Fitted
open SaddleShell
variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}
variable (B : Fitted G j₀ a C) (D : Attach C)

theorem bloom_iff (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR) (ha : G.legal a)
    (rule : ContactPolicy) :
    Nonempty (Bloom (B.dock D) rule) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · rintro ⟨M⟩
    apply B.front_necessary D M.fronts _ hs ha
    intro i j ne p q y z u w h k hi hj t ht e
    have no := M.safe p q t ht e
    cases rule with
    | original => exact F.disjoint_cells ne p.exterior.1 q.exterior.1 no
    | openFaces =>
      have he := no .front .front h.1 k.1 (B.unshared p h hi) (B.unshared q k hj)
      exact ne (Option.some.inj (congrArg Sigma.fst he))
  · intro r
    obtain ⟨M⟩ := (B.closed_iff D hs hp ha).mpr r
    exact ⟨M.for_rule rule⟩

#print axioms FreeNet.Fitted.bloom_iff
end FreeNet.Fitted
