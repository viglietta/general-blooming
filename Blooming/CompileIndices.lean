import CoordPointTest
import CoordBudget

namespace FiniteDrawing.Compile
open Occurrence

abbrev Wire (x : Binary.File) :=
  Σ d : Face x, Σ j : Slot x d, Σ k : Axis,
    (Unit ⊕ (Σ t : Bool, Fin (Register.count (expr x d j t k))))

private def axes : List Axis := [.x,.y,.z]

private def block (x : Binary.File) (d : Face x) (j : Slot x d) (k : Axis) :
    List (Unit ⊕ (Σ t : Bool, Fin (Register.count (expr x d j t k)))) :=
  Sum.inl () :: ([false,true].sigma
    (fun t => List.finRange (Register.count (expr x d j t k)))).map Sum.inr

def wires (x : Binary.File) : List (Wire x) :=
  (List.finRange x.length).sigma fun d =>
    (List.finRange (x.get d).length).sigma fun j => axes.sigma (block x d j)

def dimension (x : Binary.File) : ℕ := (wires x).length

private theorem axes_nodup : axes.Nodup := by simp [axes]
private theorem axes_mem (k : Axis) : k ∈ axes := by cases k <;> simp [axes]

theorem wires_nodup (x : Binary.File) : (wires x).Nodup := by
  unfold wires
  refine List.Nodup.sigma (List.nodup_finRange _) fun d =>
    List.Nodup.sigma (List.nodup_finRange _) fun j =>
    List.Nodup.sigma axes_nodup fun k => ?_
  rw [block,List.nodup_cons]
  exact ⟨by simp, List.Nodup.map Sum.inr_injective
    (List.Nodup.sigma (by simp) (fun _ => List.nodup_finRange _))⟩

theorem mem_wires (x : Binary.File) (w : Wire x) : w ∈ wires x := by
  obtain ⟨d,j,k,w⟩ := w
  simp only [wires,List.mem_sigma,List.mem_finRange,axes_mem,true_and]
  rcases w with ⟨⟩ | ⟨t,i⟩
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=Sum.inr) ?_)
    exact List.mem_sigma.mpr ⟨by cases t <;> simp,List.mem_finRange _⟩

local instance : DecidableEq Axis := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro e; cases e)

def number (x : Binary.File) : Wire x ≃ Fin (dimension x) :=
  (List.Nodup.getEquivOfForallMemList (wires x) (wires_nodup x) (mem_wires x)).symm

private theorem sigma_length {α : Type} {β : α → Type} (l : List α) (f : ∀ a, List (β a)) :
    (l.sigma f).length = (l.map fun a => (f a).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sigma_cons,ih]

private theorem by_index {α : Type} (l : List α) (f : α → ℕ) :
    ((List.finRange l.length).map fun i => f (l.get i)).sum = (l.map f).sum := by
  congr 1
  apply List.ext_get
  · simp
  · intro i h k
    simp

private theorem slot_count (x : Binary.File) (d : Face x) (j : Slot x d) :
    (axes.sigma (block x d j)).length =
      3 + Budget.sample Register.count ((x.get d).get j) := by
  rw [sigma_length]
  simp only [axes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,block,List.length_cons,
    List.length_map,sigma_length,List.length_finRange,expr,entry,Bool.false_eq_true,
    ite_false,ite_true,Budget.sample,Budget.vector]
  omega

private theorem face_count (x : Binary.File) (d : Face x) :
    ((List.finRange (x.get d).length).sigma fun j => axes.sigma (block x d j)).length =
      3*(x.get d).length + Budget.rowSum Register.count (x.get d) := by
  rw [sigma_length]
  simp only [slot_count]
  rw [by_index (x.get d) (fun p => 3 + Budget.sample Register.count p)]
  generalize x.get d = l
  induction l with
  | nil => simp [Budget.rowSum]
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Budget.rowSum] at ih ⊢
    omega

theorem dimension_eq (x : Binary.File) :
    dimension x = 3 * Budget.slots x + Budget.total Register.count x := by
  rw [dimension,wires,sigma_length]
  simp only [face_count]
  rw [by_index x (fun l => 3*l.length + Budget.rowSum Register.count l)]
  induction x with
  | nil => simp [Budget.slots,Budget.total]
  | cons l x ih =>
    simp only [Budget.slots,Budget.total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem dimension_bound (x : Binary.File) : dimension x ≤ (Binary.code x).length := by
  rw [dimension_eq]
  exact Budget.dimension_bound x

theorem number_get (x : Binary.File) (i : Fin (dimension x)) :
    number x ((wires x).get i) = i :=
  (number x).apply_symm_apply i

theorem numbers (x : Binary.File) :
    (wires x).map (fun w => (number x w).val) = List.range (dimension x) := by
  apply List.ext_get
  · simp [dimension]
  · intro i h k
    have hi : i < dimension x := by simpa using k
    have e := congrArg Fin.val (number_get x ⟨i,hi⟩)
    simp
    exact e

#print axioms numbers
#print axioms number
#print axioms dimension_eq
#print axioms dimension_bound
end FiniteDrawing.Compile
