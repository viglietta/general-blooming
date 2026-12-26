import SupportGuard
import DistributedBound

namespace FreeNet.Distributed
noncomputable section
open SupportGuard Relation
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] {J : Type} [Finite J]
    {U : Type} [TopologicalSpace U] [PreconnectedSpace U]

structure Braces (J U : Type) where
  D : ℝ
  R : ℝ
  T : ℕ → ℝ
  rank : J → ℕ
  sn : J → U → ℝ
  cs : J → U → ℝ
  growth : Scales D T
  small : ∀ i, T (rank i) < 1
  error : ∀ i, T (rank i) * R ≤ 1/200
  circle : ∀ i x, sn i x ^ 2 + cs i x ^ 2 = 1

namespace Braces
variable (B : Braces J U)

def limit (i : J) := B.T (B.rank i)
def closedAt (x : U) := ∀ i, |B.sn i x| ≤ B.limit i ∧ 0 ≤ B.cs i x
def openAt (x : U) := ∀ i, |B.sn i x| < B.limit i ∧ 0 < B.cs i x

def checked (i : J) (x : U) :=
  ∃ p : Bool → Sample,
    (∀ b, (p b).Good B.D B.R B.T (B.rank i)) ∧
    (p false).ideal ≤ -(9/10) ∧ 9/10 ≤ (p true).ideal ∧
    ∀ b, (p b).moving (B.rank i) (B.limit i) (B.sn i x) (B.cs i x) < -(B.limit i/4) →
      -(B.limit i/4) < (p b).fixed (B.rank i) (B.limit i) → False

omit [Finite J] [TopologicalSpace U] [PreconnectedSpace U] in
theorem strict {x : U} (h : B.closedAt x)
    (w : ∀ i, |B.sn i x| = B.limit i → B.checked i x) : B.openAt x := by
  intro i
  obtain ⟨hs,hc⟩ := h i
  have h' : |B.sn i x| < B.limit i := by
    rcases hs.eq_or_lt with e|e
    · obtain ⟨p,g,l,r,f⟩ := w i e
      exact divider_strict B.growth g (B.circle i x) hc hs (B.error i) l r f
    exact e
  refine ⟨h',hc.lt_of_ne ?_⟩
  intro bad
  have a := B.circle i x
  rw [← bad] at a
  have t : |B.sn i x| < 1 := lt_trans h' (B.small i)
  nlinarith [abs_lt.mp t]

theorem escape_test (G : Network E V) (j₀ : V) (key : E)
    (hsim : ∀ j, (G.gate j).simple) {a : E → Bool}
    (cert : ∀ {b}, ReflTransGen (Flip G.legal) a b → b key = true →
       ReflTransGen (Flip G.legal) a (fun _ => true))
    {p : U → Room E V} (hc : Continuous p)
    (sine : ∀ i, Continuous (B.sn i)) (cosine : ∀ i, Continuous (B.cs i))
    (guards : ∀ x, ClosedBox (p x) → B.closedAt x →
      ∀ i, |B.sn i x| = B.limit i → B.checked i x)
    (logic : ∀ x, ClosedBox (p x) → B.closedAt x → misses G j₀ key (p x))
    {s t : U} (hs : ClosedBox (p s)) (bs : B.closedAt s)
    (ha : Completes (bits (p s)) a) (ht : ¬ (Interior (p t) ∧ B.openAt t)) :
    ReflTransGen (Flip G.legal) a (fun _ => true) := by
  have cl : IsClosed {x | B.closedAt x} := by
    simp only [closedAt,Set.ofPred_forall,Set.ofPred_and]
    exact isClosed_iInter fun i => (isClosed_le (sine i).abs continuous_const).inter
      (isClosed_le continuous_const (cosine i))
  have op : IsOpen {x | B.openAt x} := by
    simp only [openAt,Set.ofPred_forall,Set.ofPred_and]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt (sine i).abs continuous_const).inter
      (isOpen_lt continuous_const (cosine i))
  apply escape G j₀ key hsim cert hc ((box_closed hc).inter cl) ((inside_open hc).inter op)
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs⟩ ha ht
  · exact fun _ h => ⟨Interior.closed h.1,fun i => ⟨(h.2 i).1.le,(h.2 i).2.le⟩⟩
  · exact fun _ h => h.1
  · intro x h out inside
    exact out ⟨inside,B.strict h.2 (guards x h.1 h.2)⟩
  · exact fun x h => logic x h.1 h.2

#print axioms escape_test
end Braces
end
end FreeNet.Distributed
