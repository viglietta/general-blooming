import SolverContactRadiusSlack

namespace FiniteDrawing.FiniteZero.ContactRadius.Layout
open Set
noncomputable section

abbrev dim (n m : ℕ) := n+n+m+3
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Input (n m : ℕ) := Vec (dim n m)

def fst (n m : ℕ) (z : Input n m) (i : Fin n) := z ⟨i.val,by unfold dim; omega⟩
def snd (n m : ℕ) (z : Input n m) (i : Fin n) := z ⟨n+i.val,by unfold dim; omega⟩
def slacks (n m : ℕ) (z : Input n m) (i : Fin m) := z ⟨n+n+i.val,by unfold dim; omega⟩
def root (n m : ℕ) (z : Input n m) := z ⟨n+n+m,by unfold dim; omega⟩
def early (n m : ℕ) (z : Input n m) := z ⟨n+n+m+1,by unfold dim; omega⟩
def late (n m : ℕ) (z : Input n m) := z ⟨n+n+m+2,by unfold dim; omega⟩
def objective (n m : ℕ) (z : Input n m) := (root n m z)^2

def pack {n m : ℕ} (x y : Vec n) (a : Vec m) (w e l : ℝ) (i : Fin (dim n m)) :=
  if h : i.val < n then x ⟨i.val,h⟩ else
  if h : i.val < n+n then y ⟨i.val-n,by omega⟩ else
  if h : i.val < n+n+m then a ⟨i.val-(n+n),by omega⟩ else
  if i.val = n+n+m then w else if i.val = n+n+m+1 then e else l

variable {n m : ℕ}

section
variable (x y : Vec n) (a : Vec m) (w e l : ℝ)
@[simp] theorem fst_pack : fst n m (pack x y a w e l) = x := by
  funext i
  simp [fst,pack]
@[simp] theorem snd_pack : snd n m (pack x y a w e l) = y := by
  funext i
  simp [snd,pack,show ¬n+i.val < n by omega,show n+i.val < n+n by omega]
@[simp] theorem slacks_pack : slacks n m (pack x y a w e l) = a := by
  funext i
  simp [slacks,pack,show ¬n+n+i.val < n by omega,show ¬n+n+i.val < n+n by omega,
    show n+n+i.val < n+n+m by omega]
@[simp] theorem root_pack : root n m (pack x y a w e l) = w := by
  simp [root,pack,show ¬n+n+m < n by omega,show ¬n+n+m < n+n by omega]
@[simp] theorem early_pack : early n m (pack x y a w e l) = e := by
  simp [early,pack,show ¬n+n+m+1 < n by omega,show ¬n+n+m+1 < n+n by omega]
@[simp] theorem late_pack : late n m (pack x y a w e l) = l := by
  simp [late,pack,show ¬n+n+m+2 < n by omega,show ¬n+n+m+2 < n+n by omega,
    show ¬n+n+m+2 < n+n+m by omega]
end

def project (le : m ≤ n) (x : Vec n) (i : Fin m) := x ⟨i.val,by omega⟩

theorem fst_cont (n m : ℕ) : Continuous (fst n m) :=
  continuous_pi fun _ => continuous_apply _
theorem snd_cont (n m : ℕ) : Continuous (snd n m) :=
  continuous_pi fun _ => continuous_apply _
theorem project_cont (le : m ≤ n) : Continuous (project le) :=
  continuous_pi fun _ => continuous_apply _

def points (le : m ≤ n) (K L : Set (Vec n)) (h k : Vec n → ℝ)
    (t u : ℝ) : Set (Input n m) :=
  {z | (fst n m z ∈ K ∧ h (fst n m z) + (early n m z)^2 = t) ∧
    (snd n m z ∈ L ∧ k (snd n m z) + (late n m z)^2 = u) ∧
    ∀ i, objective n m z =
      (project le (fst n m z) i - project le (snd n m z) i)^2 + (slacks n m z i)^2}

theorem presents (le : m ≤ n) (K L : Set (Vec n)) (h k : Vec n → ℝ) (t u : ℝ) :
    Presents K L h k (project le) (project le) t u
      (points le K L h k t u) (fst n m) (snd n m) (objective n m) := by
  intro x y d
  constructor
  · rintro ⟨z,⟨⟨a,b⟩,⟨c,e⟩,f⟩,rfl,rfl,rfl⟩
    exact ⟨⟨a,(le_add_of_nonneg_right (sq_nonneg _)).trans_eq b⟩,
      ⟨c,(le_add_of_nonneg_right (sq_nonneg _)).trans_eq e⟩,
      slacks n m z,root n m z,rfl,f⟩
  · rintro ⟨⟨hx,hb⟩,⟨hy,he⟩,a,w,rfl,f⟩
    let e := Real.sqrt (t-h x)
    let l := Real.sqrt (u-k y)
    have re : e^2 = t-h x := Real.sq_sqrt (sub_nonneg.mpr hb)
    have rl : l^2 = u-k y := Real.sq_sqrt (sub_nonneg.mpr he)
    refine ⟨pack x y a w e l,?_,fst_pack _ _ _ _ _ _,snd_pack _ _ _ _ _ _,?_⟩
    · simp only [points,mem_ofPred_eq,objective,fst_pack,snd_pack,root_pack,
        early_pack,late_pack,slacks_pack,re,rl]
      exact ⟨⟨hx,by ring⟩,⟨hy,by ring⟩,f⟩
    · simp [objective]

#print axioms presents
end
end FiniteDrawing.FiniteZero.ContactRadius.Layout
