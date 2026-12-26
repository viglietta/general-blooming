import DividerSpineSeam

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 300000

structure Trail where
  steps : ℕ
  pt : ℕ → Point

namespace Trail

def single (a : Point) : Trail := ⟨0,fun _ => a⟩
def pair (a b : Point) : Trail := ⟨1,fun k => if k = 0 then a else b⟩
def join (L R : Trail) : Trail :=
  ⟨L.steps+1+R.steps,fun k => if k ≤ L.steps then L.pt k else R.pt (k-(L.steps+1))⟩
def rev (L : Trail) : Trail := ⟨L.steps,fun k => L.pt (L.steps-k)⟩

variable {K : Set Point} {P : Outline K} {s : Bool} {a b c d : Point} {L R : Trail}

def step (P : Outline K) (s : Bool) (a b : Point) : Prop :=
  if s then Consecutive P b a else Consecutive P a b

structure Run (P : Outline K) (s : Bool) (L : Trail) (a b : Point) : Prop where
  first : L.pt 0 = a
  last : L.pt L.steps = b
  chain : ∀ k, k < L.steps → step P s (L.pt k) (L.pt (k+1))

def Every (L : Trail) (f : Point → Prop) : Prop := ∀ j, j ≤ L.steps → f (L.pt j)

theorem run_one (P : Outline K) (s : Bool) (a : Point) :
    Run P s (single a) a a := ⟨rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem run_two (t : step P s a b) : Run P s (pair a b) a b := by
  refine ⟨rfl,rfl,fun j h => ?_⟩
  change j < 1 at h
  obtain rfl : j = 0 := by omega
  exact t

theorem Run.reverse (h : Run P s L a b) : Run P (!s) L.rev b a := by
  refine ⟨h.last,by simpa only [rev,Nat.sub_self] using h.first,fun k hk => ?_⟩
  change k < L.steps at hk
  have z := h.chain (L.steps-(k+1)) (by omega)
  rw [show L.steps-(k+1)+1 = L.steps-k by omega] at z
  cases s <;> exact z

theorem Run.join (h : Run P s L a b) (g : Run P s R c d) (z : step P s b c) :
    Run P s (L.join R) a d := by
  constructor
  · simp only [Trail.join,Nat.zero_le,ite_true,h.first]
  · simp only [Trail.join,ite_eq_right (show ¬ L.steps+1+R.steps ≤ L.steps by omega),
      Nat.add_sub_cancel_left,g.last]
  · intro k hk
    change k < L.steps+1+R.steps at hk
    simp only [Trail.join]
    rcases lt_trichotomy k L.steps with e|e|e
    · rw [ite_eq_left e.le,ite_eq_left (show k+1 ≤ L.steps from e)]
      exact h.chain k e
    · rw [e,ite_eq_left le_rfl,ite_eq_right (by omega : ¬ L.steps+1 ≤ L.steps),
        Nat.sub_self,h.last,g.first]
      exact z
    rw [ite_eq_right (not_le.mpr e),ite_eq_right (by omega : ¬ k+1 ≤ L.steps),
      show k+1-(L.steps+1) = k-(L.steps+1)+1 by omega]
    exact g.chain _ (by omega)

variable {f g : Point → Prop}

theorem every_one (u : f a) : (single a).Every f := fun _ _ => u

theorem every_two (u : f a) (v : f b) : (pair a b).Every f := by
  intro k _
  simp only [pair]
  split
  · exact u
  exact v

theorem Every.map (h : L.Every f) (e : ∀ x, f x → g x) : L.Every g :=
  fun j u => e _ (h j u)

theorem Every.reverse (h : L.Every f) : L.rev.Every f :=
  fun _ _ => h _ (Nat.sub_le _ _)

theorem Every.join (h : L.Every f) (t : R.Every f) : (L.join R).Every f := by
  intro k hk
  simp only [Trail.join] at hk ⊢
  split
  · exact h _ (by assumption)
  exact t _ (by omega)

theorem step_flip (h : step P s a b) : step P (!s) b a := by cases s <;> exact h

theorem step_vertices (h : step P s a b) : a ∈ P.verts ∧ b ∈ P.verts := by
  cases s
  · obtain ⟨i,rfl,rfl⟩ : Consecutive P a b := h
    exact ⟨i.property,(P.next i).property⟩
  obtain ⟨i,rfl,rfl⟩ : Consecutive P b a := h
  exact ⟨(P.next i).property,i.property⟩

#print axioms Run.join
#print axioms Run.reverse
end Trail
end FreeNet.Distributed.DividerSpine
