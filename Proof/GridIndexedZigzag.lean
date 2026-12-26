import GridIndexedPorts
import IntegerTriangleLayout

namespace SaddleMount.TrianglePair.Wing.Zig
open TriangleTree.Balance.Zigzag TriangleTree.Deform
set_option maxHeartbeats 530000

variable {α : Type} {n : ℕ}

def kept (j : Cut n) := if j.val % 2 = 0 then stop j else TriangleTree.Balance.Zigzag.start j
def lost (j : Cut n) := if j.val % 2 = 0 then TriangleTree.Balance.Zigzag.start j else stop j
def following (j : Cut n) := if j.val % 2 = 0 then stop j - 1 else TriangleTree.Balance.Zigzag.start j + 1

def window (r : Bool → ℕ → α) (j : Cut n) : Window α :=
  ⟨r false (kept j),r false (lost j),r false (tip j),
    if j.val + 1 < n-1 then r false (following j) else r true (tip j),
    r true (kept j),r true (lost j),r true (tip j),
    if j.val + 1 < n-1 then r true (following j) else r false (tip j)⟩

def line (r : Bool → ℕ → α) (n : ℕ) := (List.finRange (n-1)).map (window (n:=n) r)

def Unique (r : Bool → ℕ → α) (n : ℕ) := ∀ {b c i j}, i ≤ n → j ≤ n →
  r b i = r c j → b = c ∧ i = j

theorem limits (j : Cut n) : kept j ≤ n ∧ lost j ≤ n ∧ tip j ≤ n ∧
    kept j ≠ tip j ∧ lost j ≠ tip j ∧ lost j ≠ kept j := by
  obtain ⟨a,b,c⟩ := order j
  unfold kept lost
  split <;> omega

theorem following_limits (j : Cut n) (h : j.val+1 < n-1) :
    following j ≤ n ∧ following j ≠ tip j ∧ following j ≠ kept j ∧ following j ≠ lost j := by
  unfold following kept lost tip TriangleTree.Balance.Zigzag.start stop
  split <;> omega

theorem proper {r : Bool → ℕ → α} (u : Unique r n) (j : Cut n) : (window r j).Proper := by
  obtain ⟨a,b,c,x,y,z⟩ := limits j
  have side (d : Bool) : Four.distinct (r d (tip j),r d (kept j),r d (lost j),
      if j.val + 1 < n-1 then r d (following j) else r (!d) (tip j)) := by
    refine ⟨fun h => x (u a c h).2,fun h => y (u b c h).2,?_,fun h => z (u b a h).2,?_,?_⟩
    all_goals split
    · intro h
      exact (following_limits j ‹_›).2.1 (u (following_limits j ‹_›).1 c h).2
    · intro h
      have := (u c c h).1
      cases d <;> contradiction
    · intro h
      exact (following_limits j ‹_›).2.2.1 (u (following_limits j ‹_›).1 a h).2
    · intro h
      exact x (u c a h).2.symm
    · intro h
      exact (following_limits j ‹_›).2.2.2 (u (following_limits j ‹_›).1 b h).2
    intro h
    exact y (u c b h).2.symm
  refine ⟨side false,side true,fun h => x (u a c h).2,fun h => y (u b c h).2,
    fun h => Bool.false_ne_true (u c c h).1,fun h => z (u b a h).2,
    fun h => x (u c a h).2.symm,fun h => y (u c b h).2.symm⟩

theorem next (r : Bool → ℕ → α) {i j : Cut n} (h : j.val = i.val+1) :
    (window r i).leads (window r j) := by
  have t : i.val+1 < n-1 := h ▸ j.isLt
  have a : kept j = tip i ∧ lost j = kept i ∧ tip j = following i := by
    unfold kept lost tip following TriangleTree.Balance.Zigzag.start stop
    split_ifs <;> omega
  simp only [Window.leads,window,a.1,a.2.1,a.2.2,t,ite_true,and_self]

theorem path {l : List (Window α)} (p : ∀ x ∈ l, x.Proper)
    (v : ∀ i (h : i+1 < l.length), l[i].leads l[i+1]) : Indexed l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨p x (List.mem_cons_self ..),?_,ih (fun y h => p y (List.mem_cons_of_mem _ h)) ?_⟩
    · rintro y t rfl
      exact v 0 (by simp)
    intro i h
    exact v (i+1) (by simp; omega)

theorem valid {r : Bool → ℕ → α} (u : Unique r n) : Indexed (line r n) := by
  apply path
  · intro x h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact proper u j
  intro i hi
  simp only [line,List.getElem_map,List.getElem_finRange]
  exact next r rfl

theorem first {r : Bool → ℕ → α} {w : Window α} {ws : List (Window α)}
    (e : line r n = w::ws) :
    w.a = r false n ∧ w.b = r false 0 ∧ w.d = r true n ∧ w.f = r true 0 := by
  have h : 0 < (line r n).length := by rw [e]; simp
  have a : (line r n)[0] = w := by simp [e]
  rw [← a]
  simp [line,window,kept,lost,TriangleTree.Balance.Zigzag.start,stop]

#print axioms valid
end SaddleMount.TrianglePair.Wing.Zig
