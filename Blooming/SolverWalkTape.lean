import SolverWalkGate
import SolverShortSize
import SolverShortDiv

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps

variable {X : Type} {s a b : X → Word}

theorem Space.fstField (h : Space s (fun x => pairWords (a x) (b x))) : Space s a :=
  (h.map firstWord_polyTime).change fun _ => firstWord_pair _ _

theorem Space.sndField (h : Space s (fun x => pairWords (a x) (b x))) : Space s b :=
  (h.map secondWord_polyTime).change fun _ => secondWord_pair _ _

theorem Short.unfield {n k : X → ℕ} (h : Space s (fun x => counter (n x) (k x)))
    (lt : ∀ x, k x < 2^(n x)) : Short s k :=
  ⟨_,h,fun x => counter_value (lt x)⟩

namespace Walk
open Emit (ones)

structure Request (m : X → ℕ) where
  file : X
  gate : Gate
  valid : Valid (m file) gate

variable {m : X → ℕ}

def code (s : X → Word) (z : Request m) :=
  let w := m z.file
  pairWords (s z.file) (pairWords (counter w z.gate.i)
    (pairWords (counter w z.gate.j) (pairWords (counter w z.gate.r) (counter w z.gate.t))))

def nextGate (b : Bool) (z : Request m) : Request m :=
  ⟨z.file,child (m z.file) b z.gate,valid_child z.valid b⟩

theorem next_size (b : Bool) (z : Request m) :
    (code s (nextGate b z)).length ≤ (code s z).length := by
  simp only [code,nextGate,pairWords_length,counter_length,le_refl]

variable {Y : Type} {u : Y → Word}

structure Fields (u : Y → Word) (g : Y → Gate) : Prop where
  row : Short u (fun y => (g y).i)
  col : Short u (fun y => (g y).j)
  remaining : Short u (fun y => (g y).r)
  bits : Short u (fun y => (g y).t)

theorem read (z : Y → Request m) (h : Space u (fun y => code s (z y))) :
    Space u (fun y => s (z y).file) ∧ Fields u (fun y => (z y).gate) := by
  unfold code at h
  have a := h.sndField
  have b := a.sndField
  have c := b.sndField
  exact ⟨h.fstField,
    Short.unfield a.fstField (fun y => (z y).valid.1),
    Short.unfield b.fstField (fun y => (z y).valid.2.1),
    Short.unfield c.fstField (fun y => (z y).valid.2.2.1.trans_lt Nat.lt_two_pow_self),
    Short.unfield c.sndField (fun y => (z y).valid.2.2.2.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))⟩

theorem write (z : Y → Request m) (h : Space u (fun y => s (z y).file))
    (width : Space u (fun y => ones (m (z y).file))) (v : Fields u (fun y => (z y).gate)) :
    Space u (fun y => code s (z y)) :=
  h.pair ((v.row.field width).pair ((v.col.field width).pair
    ((v.remaining.field width).pair (v.bits.field width))))

theorem Fields.step {w : Y → ℕ} (hw : Short u w) {g : Y → Gate} (v : Fields u g)
    (b : Bool) : Fields u (fun y => child (w y) b (g y)) := by
  have test := v.remaining.zero_bit
  have a := (v.bits.add v.bits).add (Short.const u b.toNat)
  constructor
  · cases b
    · apply v.row.change
      intro y
      by_cases h : (g y).r = 0 <;> simp [child,start,h]
    · apply (Short.cond test v.bits v.row).change
      intro y
      by_cases h : (g y).r = 0 <;> simp [child,start,h]
  · cases b
    · apply (Short.cond test v.bits v.col).change
      intro y
      by_cases h : (g y).r = 0 <;> simp [child,start,h]
    · apply v.col.change
      intro y
      by_cases h : (g y).r = 0 <;> simp [child,start,h]
  · apply (Short.cond test hw (v.remaining.sub (Short.const u 1))).change
    intro y
    cases b <;> by_cases h : (g y).r = 0 <;> simp [child,start,h]
  · apply (Short.cond test (Short.const u 0) a).change
    intro y
    cases b <;> by_cases h : (g y).r = 0 <;> simp [child,start,h]

theorem step_space (hm : Short s m) (hw : Space s (fun x => ones (m x))) (b : Bool) :
    Space (code (m:=m) s) (code s ∘ nextGate b) := by
  obtain ⟨h,v⟩ := read (m:=m) (s:=s) id (Space.id _)
  exact write (nextGate b) h (hw.lift Request.file h) (v.step (hm.lift Request.file h) b)

#print axioms step_space
end Walk
end Bridge.Workspace
