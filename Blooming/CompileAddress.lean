import CompileCounts
import CompileListCheck
import CompileScanProof

namespace FiniteDrawing.Compile.Indexed
open Occurrence Complexity ConvexUnfolding Bridge.Emit SectionE.RegisteredPairMaps
open Serial (addr link)
open FreeNet.Physical.Drawing (decodeFile)

def valid := ListCheck.check Scan.valid
theorem valid_poly : PolyTime valid := ListCheck.check_poly Scan.valid_poly
theorem valid_ok (w : Word) : (valid w).headD false = (decodeFile w).isSome :=
  ListCheck.check_ok Scan.valid_ok w

def At {α : Type} (l : List α) (a : α) (n : ℕ) :=
  ∃ p s, l = p ++ a :: s ∧ p.length = n

namespace At
variable {α β : Type} {l r : List α} {a : α} {j : ℕ}
theorem map (h : At l a j) (f : α → β) : At (l.map f) (f a) j := by
  obtain ⟨p,s,rfl,rfl⟩ := h
  exact ⟨p.map f,s.map f,by simp,by simp⟩
theorem left (h : At l a j) (r : List α) : At (l ++ r) a j := by
  obtain ⟨p,s,rfl,rfl⟩ := h
  exact ⟨p,s ++ r,by simp,rfl⟩
theorem right (l : List α) (h : At r a j) : At (l ++ r) a (l.length+j) := by
  obtain ⟨p,s,rfl,rfl⟩ := h
  exact ⟨l ++ p,s,by simp,by simp⟩
theorem head (a : α) (l : List α) : At (a::l) a 0 := ⟨[],l,rfl,rfl⟩
theorem cons (b : α) (h : At l a j) : At (b::l) a (1+j) := right [b] h

def early {k : ℕ} (i : Fin k) := (List.finRange k).take i.val
theorem fin {k : ℕ} (i : Fin k) :
    List.finRange k = early i ++ i :: (List.finRange k).drop (i.val+1) := by
  have h := List.take_append_drop i.val (List.finRange k)
  rw [List.drop_eq_getElem_cons (by simp : i.val < (List.finRange k).length)] at h
  simpa [early] using h.symm

theorem sum {k : ℕ} {τ : Fin k → Type} (items : ∀ i, List (τ i))
    (i : Fin k) {v : τ i} (h : At (items i) v j) :
    At ((List.finRange k).sigma items) ⟨i,v⟩
      (((early i).sigma items).length+j) := by
  have d : (List.finRange k).sigma items =
      (early i).sigma items ++ ((items i).map (Sigma.mk i) ++
        ((List.finRange k).drop (i.val+1)).sigma items) := by
    conv_lhs => rw [fin i]
    simp [List.sigma]
  rw [d]
  exact right _ ((h.map (Sigma.mk i)).left _)
end At

variable (x : Binary.File) (d : Face x) (j : Slot x d) (k : Axis)
def chunk (k : Axis) : List (Unit ⊕ (Σ t : Bool, Fin (Register.count (expr x d j t k)))) :=
  Sum.inl () :: ([false,true].sigma
    (fun t => List.finRange (Register.count (expr x d j t k)))).map Sum.inr
def bundle := [Axis.x,Axis.y,Axis.z].sigma (chunk x d j)
def panel (d : Face x) := (List.finRange (x.get d).length).sigma (bundle x d)
def prior : ℕ :=
  ((At.early d).sigma (panel x)).length + ((At.early j).sigma (bundle x d)).length
def beforeAxis : ℕ := match k with
  | .x => 0
  | .y => (chunk x d j .x).length
  | .z => (chunk x d j .x).length + (chunk x d j .y).length
def shift : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 1 + Register.count (expr x d j false k)

theorem zero_root (f : FreeNet.Physical.Formula) :
    At (List.finRange (Register.count f)) (pinRoot f) 0 := by
  have e : (pinRoot f).val = 0 := by cases f <;> rfl
  refine ⟨_,_,At.fin (pinRoot f),?_⟩
  simp [At.early,e]

abbrev Cells (k : Axis) := (Unit ⊕ (Σ t : Bool, Fin (Register.count (expr x d j t k))))
def mark : Option Bool → Cells x d j k
  | none => Sum.inl ()
  | some b => Sum.inr ⟨b,pinRoot (expr x d j b k)⟩
def fixed (b : Bool) (i : Fin (Register.count (expr x d j b k))) :
    (Σ t : Bool, Fin (Register.count (expr x d j t k))) := ⟨b,i⟩
def col (k : Axis) (v : Cells x d j k) : (Σ u : Axis, Cells x d j u) := ⟨k,v⟩

theorem chunk_at (t : Option Bool) :
    At (chunk x d j k) (mark x d j k t) (shift x d j k t) := by
  cases t with
  | none => exact At.head _ _
  | some b =>
    have a := (zero_root (expr x d j b k)).map (fixed x d j k b)
    cases b with
    | false =>
      have g := a.left ((List.finRange (Register.count (expr x d j true k))).map (fixed x d j k true) ++ [])
      exact At.cons _ (g.map Sum.inr)
    | true =>
      have h := At.cons (Sum.inl ()) ((At.right
        ((List.finRange (Register.count (expr x d j false k))).map (fixed x d j k false))
        (a.left [])).map Sum.inr)
      simp only [List.length_map,List.length_finRange,Nat.add_zero] at h
      exact h

theorem bundle_at (t : Option Bool) :
    At (bundle x d j) ⟨k,mark x d j k t⟩ (beforeAxis x d j k + shift x d j k t) := by
  have a := (chunk_at x d j k t).map (col x d j k)
  unfold bundle
  rw [List.sigma_cons,List.sigma_cons,List.sigma_cons]
  cases k with
  | x => rw [beforeAxis,Nat.zero_add]; exact a.left _
  | y =>
    rw [beforeAxis,← List.length_map (f:=col x d j .x)]
    exact At.right _ (a.left _)
  | z =>
    have h := At.right ((chunk x d j .x).map (col x d j .x))
      (At.right ((chunk x d j .y).map (col x d j .y)) (a.left []))
    simp only [List.length_map] at h
    rw [beforeAxis,Nat.add_assoc]
    exact h

theorem number_at {w : Wire x} {n : ℕ} (h : At (wires x) w n) : (number x w).val = n := by
  obtain ⟨p,s,e,rfl⟩ := h
  have i : p.length < dimension x := by rw [dimension,e]; simp
  have eq : (wires x).get ⟨p.length,i⟩ = w := by
    simp only [List.get_eq_getElem]
    simp [e]
  rw [← eq]
  exact congrArg Fin.val (number_get x ⟨p.length,i⟩)

theorem address (t : Option Bool) :
    (number x (link x t d j k)).val =
      prior x d j + beforeAxis x d j k + shift x d j k t := by
  have h := At.sum (panel x) d (At.sum (bundle x d) j (bundle_at x d j k t))
  rw [prior,add_assoc,add_assoc]
  cases t <;> exact number_at x h

#print axioms address
#print axioms valid_ok
#print axioms valid_poly
end FiniteDrawing.Compile.Indexed
