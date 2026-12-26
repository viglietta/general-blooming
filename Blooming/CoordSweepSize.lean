import CoordSweep

namespace FiniteDrawing.Sweep
variable {ι κ : Type}

inductive Test (ι : Type)
  | bot
  | atom (j : ι) (zero : Bool)
  | neg (p : Test ι)
  | both (p q : Test ι)
  | either (p q : Test ι)

namespace Test

def bit (zero : Bool) (s : Prop × Prop) := if zero then s.2 else s.1

def eval (v : ι → Prop × Prop) : Test ι → Prop
  | .bot => False
  | .atom j k => bit k (v j)
  | .neg p => ¬ eval v p
  | .both p q => eval v p ∧ eval v q
  | .either p q => eval v p ∨ eval v q

def size : Test ι → ℕ
  | .bot | .atom .. => 1
  | .neg p => 1 + size p
  | .both p q | .either p q => 1 + size p + size q

def subst (u : ι → Bool → Test κ) : Test ι → Test κ
  | .bot => .bot
  | .atom j k => u j k
  | .neg p => .neg (subst u p)
  | .both p q => .both (subst u p) (subst u q)
  | .either p q => .either (subst u p) (subst u q)

theorem eval_subst (p : Test ι) {u : ι → Bool → Test κ} {v : ι → Prop × Prop}
    {w : κ → Prop × Prop} (ok : ∀ j k, eval w (u j k) ↔ bit k (v j)) :
    eval w (subst u p) ↔ eval v p := by
  induction p <;> simp only [subst,eval, *]

theorem size_subst (p : Test ι) {u : ι → Bool → Test κ} {m : ℕ} (hm : 1 ≤ m)
    (hu : ∀ j k, size (u j k) ≤ m) : size (subst u p) ≤ m * size p := by
  induction p with
  | atom j k => simpa [size,subst] using hu j k
  | _ => simp only [size,subst,Nat.mul_add,Nat.mul_one]; omega

inductive Term (ι : Type)
  | slope (i : ι)
  | offset (i : ι)
  | opposite (i : ι)
  | minor (i j : ι)
  | scaled (i j : ι)

variable (a b : ι → ℝ)

noncomputable def value : Term ι → ℝ
  | .slope i => a i
  | .offset i => b i
  | .opposite i => -a i
  | .minor i j => det a b i j
  | .scaled i j => a i * det a b i j

def choose (g p q : Test κ) := either (both g p) (both (neg g) q)

def left (j : ι) (k : Bool) : Test (Term ι) :=
  choose (.atom (.slope j) true) (.atom (.offset j) k) (.atom (.opposite j) k)

def pivot (i j : ι) (k : Bool) : Test (Term ι) := .atom (.scaled i j) k

def right (i j : ι) (k : Bool) : Test (Term ι) :=
  choose (.atom (.minor i j) true) (.atom (.slope j) k) (pivot i j k)

def branch (p : Test ι) (i : ι) : Test (Term ι) :=
  .both (.neg (.atom (.slope i) true)) (.either (subst (pivot i) p) (subst (right i) p))

def sweep (p : Test ι) : List ι → Test (Term ι)
  | [] => subst left p
  | i :: l => .either (branch p i) (sweep p l)

theorem left_ok (p : Test ι) : eval (tag ∘ value a b) (subst left p) ↔ eval (leftmost a b) p := by
  apply eval_subst
  intro j k
  by_cases h : a j = 0 <;> simp [left,choose,eval,value,bit,tag,leftmost,h]

theorem pivot_ok (p : Test ι) (i : ι) :
    eval (tag ∘ value a b) (subst (pivot i) p) ↔ eval (atZero a b i) p := by
  apply eval_subst
  intro j k
  rfl

theorem right_ok (p : Test ι) (i : ι) :
    eval (tag ∘ value a b) (subst (right i) p) ↔ eval (justAfter a b i) p := by
  apply eval_subst
  intro j k
  by_cases h : det a b i j = 0 <;>
    simp [right,choose,pivot,eval,value,bit,tag,justAfter,atZero,h]

theorem branch_ok (p : Test ι) (i : ι) :
    eval (tag ∘ value a b) (branch p i) ↔
      a i ≠ 0 ∧ (eval (atZero a b i) p ∨ eval (justAfter a b i) p) := by
  simp only [branch,eval,pivot_ok,right_ok]
  rfl

theorem sweep_ok (p : Test ι) (l : List ι) :
    eval (tag ∘ value a b) (sweep p l) ↔
    eval (leftmost a b) p ∨ ∃ i ∈ l, a i ≠ 0 ∧ (eval (atZero a b i) p ∨ eval (justAfter a b i) p) := by
  induction l with
  | nil => simp [sweep,left_ok]
  | cons i l ih =>
    rw [sweep,eval,branch_ok,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_left_comm]

theorem correct [Finite ι] (p : Test ι) (l : List ι) (full : ∀ i, i ∈ l) :
    eval (tag ∘ value a b) (sweep p l) ↔ ∃ t : ℝ, eval (signs a b t) p := by
  rw [sweep_ok,eliminate a b (fun v => eval v p)]
  simp only [full,true_and]

theorem sweep_size (p : Test ι) (l : List ι) :
    size (sweep p l) ≤ 8 * size p + l.length * (5 + 9 * size p) := by
  have h : size (subst left p) ≤ 8 * size p :=
    size_subst p (by decide) (by intro j k; exact Nat.le_refl 8)
  induction l with
  | nil => simpa [sweep] using h
  | cons i l ih =>
    have r : size (subst (right i) p) ≤ 8 * size p :=
      size_subst p (by decide) (by intro j k; exact Nat.le_refl 8)
    have z : size (subst (pivot i) p) ≤ 1 * size p :=
      size_subst p (by decide) (by intro j k; exact Nat.le_refl 1)
    simp only [sweep,branch,size,List.length_cons]
    rw [Nat.succ_mul l.length]
    omega

def alphabet (l : List ι) : List (Term ι) :=
  l.map Term.slope ++ l.map Term.offset ++ l.map Term.opposite ++
    (l ×ˢ l).map (fun (i,j) => Term.minor i j) ++
    (l ×ˢ l).map (fun (i,j) => Term.scaled i j)

theorem alphabet_full (l : List ι) (full : ∀ i, i ∈ l) :
    ∀ k : Term ι, k ∈ alphabet l := by
  intro k
  cases k <;> simp [alphabet,full]

theorem alphabet_size (l : List ι) :
    (alphabet l).length = 3 * l.length + 2 * l.length ^ 2 := by
  simp only [alphabet,List.length_append,List.length_map,List.length_product]
  ring

theorem quadratic (p : Test ι) (l : List ι) :
    size (sweep p l) + (alphabet l).length ≤ 9 * (1 + size p + l.length) ^ 2 := by
  rw [alphabet_size]
  apply le_trans (Nat.add_le_add_right (sweep_size p l) _)
  nlinarith

#print axioms correct
#print axioms quadratic
end Test
end FiniteDrawing.Sweep
