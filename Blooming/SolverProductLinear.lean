import SolverProductApply

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddleKin
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
variable {X : Type} {s : X → Word} {A : X → Type} {c : ∀ x, A x → Word}
    {l : ∀ x, List (A x)} {p : X → ℝ}

def linearMap (a b : ℝ) : Mat := fun i j =>
  if i = 0 then (if j = 0 then a else if j = 3 then b else 0) else 0

theorem linear_act (a b : ℝ) (p : V) : (act (linearMap a b) p).x = a*p.x + b := by
  simp [act,coord,linearMap]

theorem linear_run (a b : ∀ x, A x → ℝ)
    (labels : Computes s (fun x => encodeList ((l x).map (c x))))
    (ha : Scalar (Computes.extend s c) (fun y => a y.1 y.2))
    (hb : Scalar (Computes.extend s c) (fun y => b y.1 y.2)) (start : Scalar s p) :
    Scalar s (fun x => (l x).foldl (fun z i => a x i * z + b x i) (p x)) := by
  let f := fun x (i : A x) => linearMap (a x i) (b x i)
  have step : ∀ i j, Scalar (Computes.extend s c) (fun y => f y.1 y.2 i j) := by
    intro i j
    by_cases r : i = 0
    · by_cases u : j = 0
      · simp only [f,linearMap,ite_eq_left r,ite_eq_left u]; exact ha
      · by_cases v : j = 3
        · simp only [f,linearMap,ite_eq_left r,ite_eq_right u,ite_eq_left v]; exact hb
        · simp only [f,linearMap,ite_eq_left r,ite_eq_right u,ite_eq_right v]; exact Scalar.zero _
    · simp only [f,linearMap,ite_eq_right r]; exact Scalar.zero _
  let q := fun x => V.mk (p x) 0 0
  have z : VectorData s q := ⟨start,Scalar.zero _,Scalar.zero _⟩
  apply (matrix_run f labels step z).fst.change
  intro x
  suffices ∀ (k : List (A x)) (w : V), (k.foldl (fun v i => act (f x i) v) w).x =
      k.foldl (fun t i => a x i * t + b x i) w.x from this _ _
  intro k
  induction k with
  | nil => exact fun _ => rfl
  | cons i k ih =>
    intro w
    rw [List.foldl_cons,List.foldl_cons,ih]
    simp only [f,linear_act]

#print axioms linear_run
end
end FreeNet.Distributed.Twelve.ShellScale.Code
