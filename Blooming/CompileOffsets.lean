import CompileAddress

namespace FiniteDrawing.Compile.Indexed
open Complexity ConvexUnfolding Occurrence Bridge.GateInit
open SectionE.RegisteredPairMaps SectionI.Reg
open Bridge.Emit (ones range_spec concat concat_spec concat_poly)
open Serial (addr blocks blocks_poly blocks_spec link)

theorem ones_add (a b : ℕ) : ones a ++ ones b = ones (a+b) := by
  simp only [ones,List.replicate_add]

theorem ones_sigma {α : Type} {τ : α → Type} (l : List α) (f : ∀ a, List (τ a)) :
    l.flatMap (fun i => ones (f i).length) = ones (l.sigma f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,ih,ones_add,List.sigma_cons,List.length_append,List.length_map]

def earlier (read : Word → Word) :=
  concat read firstWord (fun w => rangeW (secondWord w))
theorem earlier_poly {read} (h : PolyTime read) : PolyTime (earlier read) :=
  concat_poly h firstWord_polyTime (rangeW_polyTime.comp secondWord_polyTime)

theorem early_spec {n : ℕ} (i : Fin n) {τ : Fin n → Type} (f : ∀ j, List (τ j))
    (read : Word → Word) (w : Word) (g : ∀ j, read (addr w j.val) = ones (f j).length) :
    earlier read (addr w i.val) = ones ((At.early i).sigma f).length := by
  have e : (At.early i).map Fin.val = List.range i.val := by
    apply List.ext_get
    · simp [At.early]
    intro j u v
    simp [At.early]
  unfold earlier
  rw [concat_spec _ _ _ _ _ (by rw [addr,secondWord_pair,range_spec]),addr,firstWord_pair,
    ← e,List.flatMap_map,List.flatMap_map,← ones_sigma]
  congr 1
  exact funext g

def count (t : Bool) (k : Axis) (w : Word) := Scan.size (coordinate t k w)
def column (k : Axis) (w : Word) := ones 1 ++ count false k w ++ count true k w
def sampleSize (w : Word) := column .x w ++ column .y w ++ column .z w
def rowSize := blocks slots sampleSize
def dim := blocks faces rowSize

theorem count_poly (t k) : PolyTime (count t k) := Scan.size_poly.comp (coordinate_poly t k)
theorem column_poly (k) : PolyTime (column k) :=
  cat_poly (cat_poly (const_poly _) (count_poly _ _)) (count_poly _ _)
theorem sampleSize_poly : PolyTime sampleSize :=
  cat_poly (cat_poly (column_poly _) (column_poly _)) (column_poly _)
theorem rowSize_poly : PolyTime rowSize := blocks_poly slots_poly sampleSize_poly
theorem dim_poly : PolyTime dim := blocks_poly faces_poly rowSize_poly

variable (x : Binary.File) (d : Face x) (j : Slot x d)
def loc := addr (addr (Binary.code x) d.val) j.val
theorem count_ok (t k) : count t k (loc x d j) = ones (Register.count (expr x d j t k)) := by
  rw [count,loc,coordinate_ok,Scan.size_ok]

theorem column_ok (k) : column k (loc x d j) = ones (chunk x d j k).length := by
  rw [column,count_ok,count_ok,ones_add,ones_add]
  congr 1
  simp only [chunk,List.length_cons,List.length_map,List.sigma_cons,List.nil_sigma,
    List.length_append,List.length_finRange,List.length_nil]
  omega
theorem sampleSize_ok : sampleSize (loc x d j) = ones (bundle x d j).length := by
  rw [sampleSize,column_ok,column_ok,column_ok,ones_add,ones_add]
  congr 1
  simp [bundle,Nat.add_assoc]
theorem rowSize_ok : rowSize (addr (Binary.code x) d.val) = ones (panel x d).length := by
  rw [rowSize,blocks_spec _ _ _ _ ((counts x).2 d) _ (sampleSize_ok x d)]
  exact ones_sigma _ (bundle x d)
theorem dim_ok : dim (Binary.code x) = ones (dimension x) := by
  rw [dim,blocks_spec _ _ _ _ (counts x).1 _ (rowSize_ok x)]
  exact ones_sigma _ (panel x)

def firstCells (w : Word) := earlier rowSize (firstWord w) ++ earlier sampleSize w
def firstAxes (k : Axis) (w : Word) := match k with
  | .x => []
  | .y => column .x w
  | .z => column .x w ++ column .y w
def firstTerms (t : Option Bool) (k : Axis) (w : Word) := match t with
  | none => []
  | some false => ones 1
  | some true => ones 1 ++ count false k w
def index (t : Option Bool) (k : Axis) (w : Word) :=
  firstCells w ++ firstAxes k w ++ firstTerms t k w

theorem firstAxes_poly (k) : PolyTime (firstAxes k) := by
  cases k
  · exact const_poly []
  · exact column_poly _
  · exact cat_poly (column_poly _) (column_poly _)
theorem firstTerms_poly (t k) : PolyTime (firstTerms t k) := by
  rcases t with _|(_|_)
  · exact const_poly []
  · exact const_poly _
  · exact cat_poly (const_poly _) (count_poly _ _)
private theorem combine {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => f (firstWord w) ++ g w) :=
  cat_poly (hf.comp firstWord_polyTime) hg

theorem firstCells_poly : PolyTime firstCells :=
  combine (earlier_poly rowSize_poly) (earlier_poly sampleSize_poly)
theorem index_poly (t k) : PolyTime (index t k) := by
  unfold index
  exact cat_poly (cat_poly firstCells_poly (firstAxes_poly k)) (firstTerms_poly t k)

theorem firstCells_ok : firstCells (loc x d j) = ones (prior x d j) := by
  have h : firstWord (loc x d j) = addr (Binary.code x) d.val := firstWord_pair _ _
  rw [firstCells,h,loc,early_spec d (panel x) _ _ (rowSize_ok x),
    early_spec j (bundle x d) _ _ (sampleSize_ok x d),ones_add]
  rfl

theorem index_ok (t k) : index t k (loc x d j) = ones ((number x) (link x t d j k)).val := by
  have u : firstAxes k (loc x d j) = ones (beforeAxis x d j k) := by
    cases k <;> simp [firstAxes,beforeAxis,column_ok,ones_add]; rfl
  have v : firstTerms t k (loc x d j) = ones (shift x d j k t) := by
    rcases t with _|(_|_) <;> simp [firstTerms,shift,count_ok,ones_add]; rfl
  rw [index,firstCells_ok,u,v,ones_add,ones_add,address]

#print axioms dim_poly
#print axioms dim_ok
#print axioms index_poly
#print axioms index_ok
end FiniteDrawing.Compile.Indexed
