import CompileLine
namespace FiniteDrawing.Compile
open Sweep
variable {V A B : Type} {n : ℕ}
def small (b : ℕ) : Poly V → Prop
  | .lit z => z.natAbs ≤ 2^b
  | .var _ => True
  | .add p q | .mul p q => small b p ∧ small b q
def nodes : Poly V → ℕ
  | .lit _ | .var _ => 1
  | .add p q | .mul p q => 1 + nodes p + nodes q
def cover (ok : A → Prop) : Test A → Prop
  | .bot => True
  | .atom j _ => ok j
  | .neg p => cover ok p
  | .both p q | .either p q => cover ok p ∧ cover ok q
def short (b k : ℕ) (p : Poly V) := small b p ∧ nodes p ≤ k
def bounded (b k : ℕ) (p : QF V) := cover (short b k) p
def compact (b k : ℕ) (p : Line V n) := short b k p.base ∧ ∀ i, short b k (p.cf i)
theorem each_size (l : List A) (g : A → Test B) {k : ℕ} (h : ∀ i, (g i).size ≤ k) :
    (each l g).size ≤ 2+l.length*(1+k) := by
  induction l with
  | nil => simp [each,trueF,Test.size]
  | cons a l ih =>
    change 1 + (g a).size + (each l g).size ≤ _
    rw [List.length_cons,Nat.succ_mul]
    have := h a
    omega
theorem allFin_size (n : ℕ) (g : Fin n → Test B) {k : ℕ} (h : ∀ i, (g i).size ≤ k) :
    (allFin n g).size ≤ 2+n*(1+k) := by
  simpa [allFin] using each_size (List.finRange n) g h
theorem cover_each {ok : B → Prop} (l : List A) (g : A → Test B)
    (h : ∀ i, cover ok (g i)) : cover ok (each l g) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a,ih⟩
theorem cover_allFin {ok : B → Prop} (n : ℕ) (g : Fin n → Test B)
    (h : ∀ i, cover ok (g i)) : cover ok (allFin n g) :=
  cover_each _ _ h
end FiniteDrawing.Compile
