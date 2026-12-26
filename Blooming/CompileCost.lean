import CompileFile
import CompileBudget
namespace FiniteDrawing.Compile
open Sweep Occurrence SaddleShell FreeNet.Physical
variable {A V : Type} {b k l n : ℕ} {P : A → Prop} {p q : Test A}

structure Cost (P : A → Prop) (k : ℕ) (p : Test A) : Prop where
  size : p.size ≤ k
  terms : cover P p

theorem Cost.widen (h : Cost P k p) (a : k ≤ n) : Cost P n p := ⟨h.size.trans a,h.terms⟩
theorem Cost.both (h : Cost P k p) (g : Cost P l q) : Cost P (1+k+l) (.both p q) :=
  ⟨Nat.add_le_add (Nat.add_le_add_left h.size 1) g.size,h.terms,g.terms⟩
theorem Cost.either (h : Cost P k p) (g : Cost P l q) : Cost P (1+k+l) (.either p q) :=
  ⟨Nat.add_le_add (Nat.add_le_add_left h.size 1) g.size,h.terms,g.terms⟩
theorem Cost.arrow (h : Cost P k p) (g : Cost P l q) : Cost P (2+k+l) (imp p q) :=
  ⟨by have hh := h.size; have gg := g.size; simp only [imp,Test.size]; omega,h.terms,g.terms⟩
def timesAll (n k : ℕ) := 2+n*(1+k)
theorem repeatCost {m : ℕ} (h : m ≤ n) (g : Fin m → Test A)
    (t : ∀ i, Cost P k (g i)) : Cost P (timesAll n k) (allFin m g) :=
  ⟨(allFin_size _ g (fun i => (t i).size)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 2),cover_allFin _ _ (fun i => (t i).terms)⟩

theorem cost_more {f : QF V} (h : Cost (short b k) n f) (le : k ≤ l) :
    Cost (short b l) n f := by
  refine ⟨h.size,?_⟩
  have ht := h.terms
  clear h
  induction f with
  | bot => trivial
  | atom => exact ⟨ht.1,ht.2.trans le⟩
  | neg _ ih => exact ih ht
  | both _ _ a c | either _ _ a c => exact ⟨a ht.1,c ht.2⟩

def tiny (b : ℕ) (p : Corn V) :=
  short b 1 p.1 ∧ short b 1 p.2.1 ∧ short b 1 p.2.2
theorem delta_short {p q : Poly V} (a : short b 1 p) (c : short b 1 q) :
    short b 5 (p.sub q) := by
  have h : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  simp only [short] at a c
  simp [short,Poly.sub,Poly.opp,small,nodes,a.1,c.1,h]
  omega
theorem eq_short {p q : Corn V} (a : tiny b p) (c : tiny b q) :
    Cost (short b 5) 5
      (.both (eq (p.1.sub q.1)) (.both (eq (p.2.1.sub q.2.1)) (eq (p.2.2.sub q.2.2)))) :=
  ⟨le_rfl,delta_short a.1 c.1,delta_short a.2.1 c.2.1,delta_short a.2.2 c.2.2⟩
theorem dist_short {p q : Corn V} (a : tiny b p) (c : tiny b q) :
    short b 35 (distance p q) := by
  have h := delta_short a.1 c.1
  have i := delta_short a.2.1 c.2.1
  have j := delta_short a.2.2 c.2.2
  simp only [short] at h i j
  simp only [distance,sq,short,small,nodes,h.1,i.1,j.1,true_and]
  omega
theorem dist_pair {p q u v : Corn V} (a : tiny b p) (c : tiny b q) (d : tiny b u) (e : tiny b v) :
    Cost (short b 73) 1 (eq ((distance p q).sub (distance u v))) := by
  have h := dist_short a c
  have i := dist_short d e
  have g : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  refine ⟨le_rfl,?_⟩
  simp only [short] at h i
  simp [eq,cover,Poly.sub,Poly.opp,short,nodes,small,g,h.1,i.1]
  omega

def width (x : Binary.File) := (Binary.code x).length
variable (x : Binary.File)
theorem rows : x.length ≤ width x := by
  have h := Budget.file_bound x
  unfold width
  omega
theorem source_le {l : List A} (f : A → ℕ) {a : A} (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    have := ih e
    omega
theorem cols (i : Face x) : (x.get i).length ≤ width x := by
  have h := Budget.file_bound x
  have t : (x.get i).length ≤ Budget.slots x := source_le List.length (x.get_mem i)
  unfold width
  omega
theorem entry_bound (d : Face x) (j : Slot x d) (k : Axis) (t : Bool)
    (f : Formula → ℕ) : f (expr x d j t k) ≤ Budget.total f x := by
  have a : Budget.rowSum f (x.get d) ≤ Budget.total f x :=
    source_le (Budget.rowSum f) (x.get_mem d)
  have u : Budget.sample f ((x.get d).get j) ≤ Budget.rowSum f (x.get d) :=
    source_le (Budget.sample f) ((x.get d).get_mem j)
  apply le_trans _ (u.trans a)
  cases t <;> cases k <;> simp only [expr,entry,Budget.sample,Budget.vector,ite_false,
    ite_true,Bool.false_eq_true] <;> omega

def pureRows (b : ℕ) (a : Corners (V:=V) x) := ∀ i j, tiny b (a i j)
theorem moving_pure : pureRows x b (moving x) := by
  intro d j
  exact ⟨⟨trivial,le_rfl⟩,⟨trivial,le_rfl⟩,⟨trivial,le_rfl⟩⟩
theorem pinned_pure (t : Bool) : pureRows x b (pinned x t) := by
  intro d j
  exact ⟨⟨trivial,le_rfl⟩,⟨trivial,le_rfl⟩,⟨trivial,le_rfl⟩⟩
variable {a y : Corners (V:=V) x}
theorem equal_cost (h : pureRows x b a) (g : pureRows x b y) :
    Cost (short b 5) (timesAll (width x) (timesAll (width x) 5)) (equalTest x a y) :=
  repeatCost (rows x) _ fun i => repeatCost (cols x i) _ fun j => eq_short (g i j) (h i j)
theorem rigid_cost (h : pureRows x b a) (g : pureRows x b y) :
    Cost (short b 73) (timesAll (width x) (timesAll (width x) (timesAll (width x) 1)))
      (rigidTest x a y) :=
  repeatCost (rows x) _ fun i => repeatCost (cols x i) _ fun j =>
    repeatCost (cols x i) _ fun k => dist_pair (g i j) (g i k) (h i j) (h i k)
end FiniteDrawing.Compile
