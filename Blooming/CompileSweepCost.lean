import CompileSweep
import CompileBudget

namespace FiniteDrawing.Compile
open Sweep
variable {A B V : Type} {n : ℕ}

theorem tree_nonempty (p : Test A) : 1 ≤ p.size := by
  cases p <;> simp only [Test.size] <;> omega

theorem atoms_length (p : Test A) : (atoms p).length ≤ p.size := by
  induction p <;> simp only [atoms,Test.size,List.length_nil,List.length_cons,
    List.length_append] <;> omega

theorem decorate_size (l : List A) (p : Test A) (h : ∀ i ∈ atoms p, i ∈ l) :
    (decorate l p h).size = p.size := by
  induction p with
  | bot | atom => rfl
  | neg p ih => exact congrArg (fun m : ℕ => 1 + m) (ih h)
  | both p q ih jh | either p q ih jh => rw [decorate,Test.size,Test.size,ih,jh]

theorem mapTest_size (u : A → B) (p : Test A) : (mapTest u p).size = p.size := by
  unfold mapTest
  induction p <;> simp only [Test.subst,Test.size, *]

theorem step_size (p : Block V (n+1)) : (step p).size ≤ 22 * p.size^2 := by
  rw [step,mapTest_size]
  apply (Test.sweep_size _ _).trans
  rw [decorate_size,List.length_attach]
  have count := Nat.mul_le_mul_right (5 + 9 * p.size) (atoms_length p)
  have pos := Nat.mul_le_mul_left p.size (tree_nonempty p)
  nlinarith only [count,pos]

theorem project_size_aux (p : Block V n) :
    22 * (project n p).size ≤ (22 * p.size)^(2^n) := by
  induction n with
  | zero => simp [project,mapTest_size]
  | succ n ih =>
    rw [project]
    apply (ih (step p)).trans
    rw [pow_succ 2 n,mul_comm (2^n) 2,pow_mul]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ 22 * (22 * p.size^2) := Nat.mul_le_mul_left _ (step_size p)
      _ = (22*p.size)^2 := by ring

theorem project_size (p : Block V n) :
    (project n p).size ≤ (22 * p.size)^(2^n) := by
  have h := project_size_aux p
  omega

theorem forallBlock_size (p : Block V n) :
    (forallBlock p).size ≤ (22 * (1 + p.size))^(2^n) := by
  have h := project_size_aux (.neg p)
  have ne := tree_nonempty (project n (.neg p))
  rw [forallBlock,Test.size]
  rw [Test.size] at h
  omega

variable {b k m : ℕ}

namespace SweepCost

theorem all_atoms {ok : A → Prop} {p : Test A} (h : cover ok p) : ∀ a ∈ atoms p, ok a := by
  induction p with
  | bot => simp [atoms]
  | atom i e => simpa [atoms,cover] using h
  | neg _ ih => exact ih h
  | both p q ih jh | either p q ih jh =>
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih h.1 _ ha
    · exact jh h.2 _ ha

theorem map_cover {ok : B → Prop} {u : A → B} (p : Test A)
    (h : ∀ a, ok (u a)) : cover ok (mapTest u p) := by
  induction p with
  | bot => exact True.intro
  | atom => exact h _
  | neg _ ih => exact ih
  | both _ _ ih jh | either _ _ ih jh => exact ⟨ih,jh⟩

theorem base_cover {p : Block V 0} (h : cover (compact b k) p) :
    bounded b k (mapTest Line.base p) := by
  induction p with
  | bot => exact True.intro
  | atom => exact h.1
  | neg _ ih => exact ih h
  | both _ _ ih jh | either _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

theorem longer {p : Poly V} (h : short b k p) (le : k ≤ m) : short b m p :=
  ⟨h.1,h.2.trans le⟩

theorem larger {p : Line V n} (h : compact b k p) (le : k ≤ m) : compact b m p :=
  ⟨longer h.1 le,fun i => longer (h.2 i) le⟩

theorem extend {p : QF V} (h : bounded b k p) (le : k ≤ m) : bounded b m p := by
  induction p with
  | bot => exact True.intro
  | atom => exact longer h le
  | neg _ ih => exact ih h
  | both _ _ ih jh | either _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

theorem minusOne : short b 1 (.lit (-1) : Poly V) := by
  refine ⟨?_,le_rfl⟩
  change 1 ≤ 2^b
  exact Nat.one_le_two_pow

theorem const {p : Poly V} (h : short b k p) (pos : 1 ≤ k) :
    compact b k (Line.const p : Line V n) :=
  ⟨h,fun _ => ⟨Nat.zero_le _,pos⟩⟩

theorem opposite {p : Poly V} (h : short b k p) : short b (k+2) p.opp :=
  ⟨⟨minusOne.1,h.1⟩,by
    change 1 + 1 + nodes p ≤ k + 2
    have := h.2
    omega⟩

theorem tail {p : Line V (n+1)} (h : compact b k p) : compact b k p.tail :=
  ⟨h.1,fun i => h.2 i.succ⟩

theorem times {p : Line V n} {c : Poly V} (h : short b k c) (t : compact b m p) :
    compact b (1+k+m) (p.times c) := by
  have mul (x : Poly V) (s : short b m x) : short b (1+k+m) (c.mul x) :=
    ⟨⟨h.1,s.1⟩,Nat.add_le_add (Nat.add_le_add_left h.2 1) s.2⟩
  exact ⟨mul _ t.1,fun i => mul _ (t.2 i)⟩

theorem sub {p q : Line V n} (h : compact b k p) (t : compact b m q) :
    compact b (3+k+m) (p.sub q) := by
  have diff (x y : Poly V) (hx : short b k x) (hy : short b m y) :
      short b (3+k+m) (x.add y.opp) := by
    have r := opposite hy
    refine ⟨⟨hx.1,r.1⟩,?_⟩
    change 1 + nodes x + nodes y.opp ≤ 3+k+m
    have := hx.2
    have := r.2
    omega
  exact ⟨diff _ _ h.1 t.1,fun i => diff _ _ (h.2 i) (t.2 i)⟩

theorem minor_bound {p q : Line V (n+1)} (h : compact b k p) (t : compact b k q) :
    compact b (4*k+5) (minor p q) :=
  larger (sub (times (h.2 0) (tail t)) (times (t.2 0) (tail h))) (by omega)

theorem emit_bound {f : A → Line V (n+1)} (h : ∀ i, compact b k (f i))
    (t : Test.Term A) : compact b (5*k+6) (emit f t) := by
  cases t with
  | slope i => exact const (longer ((h i).2 0) (by omega)) (by omega)
  | offset i => exact larger (tail (h i)) (by omega)
  | opposite i => exact const (longer (opposite ((h i).2 0)) (by omega)) (by omega)
  | minor i j => exact larger (minor_bound (h i) (h j)) (by omega)
  | scaled i j =>
    exact larger (times ((h i).2 0) (minor_bound (h i) (h j))) (by omega)

end SweepCost

theorem step_bounded {p : Block V (n+1)} (h : cover (compact b k) p) :
    cover (compact b (5*k+6)) (step p) := by
  unfold step
  apply SweepCost.map_cover
  exact SweepCost.emit_bound (fun i => SweepCost.all_atoms h _ i.property)

theorem project_bounded {p : Block V n} (h : cover (compact b k) p) :
    bounded b (5^n * (k+2)) (project n p) := by
  induction n generalizing k with
  | zero =>
    rw [project]
    exact SweepCost.extend (SweepCost.base_cover h) (by simp)
  | succ n ih =>
    rw [project]
    apply SweepCost.extend (ih (step_bounded h))
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem forallBlock_bounded {p : Block V n} (h : cover (compact b k) p) :
    bounded b (5^n * (k+2)) (forallBlock p) :=
  project_bounded (p:=.neg p) h

#print axioms project_bounded
#print axioms forallBlock_bounded
#print axioms project_size
#print axioms forallBlock_size
end FiniteDrawing.Compile
