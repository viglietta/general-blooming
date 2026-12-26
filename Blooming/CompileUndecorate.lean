import CompileSweep

namespace FiniteDrawing.Compile
open Sweep
variable {V A B C : Type} {n : ℕ}

def leftTest (j : Line V (n+1)) (b : Bool) : Block V n :=
  mapTest (emit id) (Test.left j b)
def pivotTest (i j : Line V (n+1)) (b : Bool) : Block V n :=
  mapTest (emit id) (Test.pivot i j b)
def rightTest (i j : Line V (n+1)) (b : Bool) : Block V n :=
  mapTest (emit id) (Test.right i j b)
def branchTest (p : Block V (n+1)) (i : Line V (n+1)) : Block V n :=
  Test.both (.neg (.atom (.const i.lead) true))
    (.either (Test.subst (pivotTest i) p) (Test.subst (rightTest i) p))

theorem subst_decorate (l : List A) (u : {i // i ∈ l} → Bool → Test B)
    (f : B → C) (v : A → Bool → Test C)
    (hv : ∀ i k, mapTest f (u i k) = v i.val k)
    (p : Test A) (h : ∀ i ∈ atoms p, i ∈ l) :
    mapTest f (Test.subst u (decorate l p h)) = Test.subst v p := by
  induction p with
  | bot => rfl
  | atom i k => exact hv ⟨i,h i (by simp [atoms])⟩ k
  | neg p ih => exact congrArg Test.neg (ih h)
  | both p q ih ig => exact congrArg₂ Test.both (ih _) (ig _)
  | either p q ih ig => exact congrArg₂ Test.either (ih _) (ig _)

theorem branch_decorate (p : Block V (n+1)) (i : {i // i ∈ atoms p}) :
    mapTest (emit Subtype.val) (Test.branch (decorate (atoms p) p fun _ h => h) i) =
      branchTest p i.val := by
  have a := subst_decorate (atoms p) (Test.pivot i) (emit Subtype.val)
    (pivotTest i.val) (fun _ _ => rfl) p (fun _ h => h)
  have b := subst_decorate (atoms p) (Test.right i) (emit Subtype.val)
    (rightTest i.val) (fun _ _ => rfl) p (fun _ h => h)
  exact congrArg (Test.both (.neg (.atom (.const i.val.lead) true)))
    (congrArg₂ Test.either a b)

theorem sweep_decorate (p : Block V (n+1)) (l : List {i // i ∈ atoms p}) :
    mapTest (emit Subtype.val) (Test.sweep (decorate (atoms p) p fun _ h => h) l) =
      (l.map Subtype.val).foldr (fun i acc => Test.either (branchTest p i) acc)
        (Test.subst leftTest p) := by
  induction l with
  | nil =>
    exact subst_decorate (atoms p) Test.left (emit Subtype.val)
      leftTest (fun _ _ => rfl) p (fun _ h => h)
  | cons i l ih =>
    exact congrArg₂ Test.either (branch_decorate p i) ih

theorem undecorate (p : Block V (n+1)) :
    step p = (atoms p).foldr (fun i acc => Test.either (branchTest p i) acc)
      (Test.subst leftTest p) := by
  rw [step,sweep_decorate]
  simp

#print axioms undecorate
end FiniteDrawing.Compile
