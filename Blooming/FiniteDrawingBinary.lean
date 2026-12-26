import BitPhysicalVectors
import FiniteDrawing

noncomputable section
namespace FiniteDrawing.Binary
open SaddleShell FreeNet.Physical Complexity ConvexUnfolding
open SectionF.RegisteredListFold (encodeList pairWords_ne_nil)
open scoped Classical

abbrev Vec := Formula × Formula × Formula
abbrev Sample := Vec × Vec
abbrev File := List (List Sample)

def shallow (d : ℕ) (x : Vec) := x.1.depth ≤ d ∧ x.2.1.depth ≤ d ∧ x.2.2.depth ≤ d
def bounded (d : ℕ) (s : Sample) := shallow d s.1 ∧ shallow d s.2
def depthBound (d : ℕ) (x : File) := ∀ l ∈ x, ∀ s ∈ l, bounded d s

def point (x : Vec) : Point := (x.1.eval,x.2.1.eval,x.2.2.eval)
def coords (s : Sample) := (point s.1,point s.2)
def row (xs : List Sample) := (xs.map coords).toFinset
def data (x : File) : Data (Fin x.length) := fun i => row (x.get i)

def encodeVec (x : Vec) :=
  pairWords x.1.code (pairWords x.2.1.code x.2.2.code)
def encodeSample (s : Sample) := pairWords (encodeVec s.1) (encodeVec s.2)
def pack {α : Type} (f : α → Word) (xs : List α) := encodeList (xs.map f)
def code : File → Word := pack (pack encodeSample)

theorem vec_inj : Function.Injective encodeVec := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  obtain ⟨h1,h2⟩ := Formula.pair_inj h
  obtain ⟨h2,h3⟩ := Formula.pair_inj h2
  exact Prod.ext (Formula.injective h1) (Prod.ext (Formula.injective h2) (Formula.injective h3))

theorem sample_inj : Function.Injective encodeSample := by
  intro p q h
  obtain ⟨a,b⟩ := Formula.pair_inj h
  exact Prod.ext (vec_inj a) (vec_inj b)

theorem pack_inj {α : Type} {f : α → Word} (hf : Function.Injective f) :
    Function.Injective (pack f) := by
  intro a
  induction a with
  | nil =>
    rintro (_|⟨x,xs⟩) h
    · rfl
    · exact (pairWords_ne_nil _ _ h.symm).elim
  | cons a as ih =>
    rintro (_|⟨b,bs⟩) h
    · exact (pairWords_ne_nil _ _ h).elim
    · simp only [pack,List.map_cons,encodeList] at h
      obtain ⟨h1,h2⟩ := Formula.pair_inj h
      exact congrArg₂ List.cons (hf h1) (ih h2)

theorem injective : Function.Injective code := pack_inj (pack_inj sample_inj)

theorem pack_bound {α : Type} (f : α → Word) (xs : List α) {k : ℕ}
    (h : ∀ x ∈ xs, (f x).length ≤ k) : (pack f xs).length ≤ xs.length * (2*k+1) := by
  induction xs with
  | nil => simp [pack,encodeList]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change (pairWords (f x) (pack f xs)).length ≤ _
    rw [pairWords_length,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem vec_bound {t d : ℕ} {P : Point} (h : Spatial t d P) :
    ∃ x, point x = P ∧ shallow d x ∧ (encodeVec x).length ≤ 5*budget t d+2 := by
  obtain ⟨⟨x,hx,dx,kx⟩,⟨y,hy,dy,ky⟩,⟨z,hz,dz,kz⟩⟩ := h
  refine ⟨(x,y,z),Prod.ext hx (Prod.ext hy hz),⟨dx,dy,dz⟩,?_⟩
  simp only [encodeVec,pairWords_length]
  omega

theorem sample_bound {t d : ℕ} {v : Point × Point} (hp : Spatial t d v.1)
    (hq : Spatial t d v.2) :
    ∃ x, coords x = v ∧ bounded d x ∧ (encodeSample x).length ≤ 15*budget t d+7 := by
  obtain ⟨p,a,da,b⟩ := vec_bound hp
  obtain ⟨q,c,dc,e⟩ := vec_bound hq
  refine ⟨(p,q),Prod.ext a c,⟨da,dc⟩,?_⟩
  simp only [encodeSample,pairWords_length]
  omega

end FiniteDrawing.Binary
