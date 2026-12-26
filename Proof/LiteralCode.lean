import DevelopMachine
import CompileListCheck

namespace ContinuousBlooming.Drawings.Integer
open Complexity ConvexUnfolding FiniteDrawing FreeNet.Physical
open Bridge.GateInit Bridge.Emit Bridge.SourceSpace
open TargetRuntime.BinaryArithmetic SectionE.RegisteredPairMaps
open ExplicitFile.Assembly (cell cell_ok cell_poly signed)
open Compile.ListCheck

abbrev Triple := ℤ × ℤ × ℤ
abbrev Sample := Triple × Triple
abbrev File := List (List Sample)

def vectorOf (p : Triple) : Binary.Vec :=
  (ExplicitFile.literal p.1, ExplicitFile.literal p.2.1, ExplicitFile.literal p.2.2)

def entry (p : Sample) : Binary.Sample := (vectorOf p.1, vectorOf p.2)

def embed (f : File) : Binary.File := f.map (List.map entry)

def code (f : File) : Word := Binary.code (embed f)

def clear (d : ℕ) (p : ExplicitFile.Triple) : Triple :=
  (ExplicitFile.scaled d p.1, ExplicitFile.scaled d p.2.1, ExplicitFile.scaled d p.2.2)

def ofMesh (x : ExplicitFile.Mesh) : File :=
  x.map (List.map fun p => (clear (ExplicitFile.common x) p.1, clear (ExplicitFile.common x) p.2))

theorem embed_ofMesh (x : ExplicitFile.Mesh) : embed (ofMesh x) = ExplicitFile.make x := by
  simp only [embed,ofMesh,ExplicitFile.make,List.map_map,Function.comp_def]
  rfl

theorem code_ofMesh (x : ExplicitFile.Mesh) : code (ofMesh x) = Binary.code (ExplicitFile.make x) :=
  congrArg Binary.code (embed_ofMesh x)

theorem trim_positive (p : Word) (h : value p ≠ 0) :
    trim p = Bridge.Controller.field ((value p).log2+1) (value p) := by
  have upper := trim_length_of_value_lt p _ Nat.lt_log2_self
  have lower : (value p).log2 < (trim p).length := by
    apply (Nat.log2_lt h).mpr
    have a := Bridge.Controller.value_bound (trim p)
    rwa [conv,trim_value] at a
  have eq : (value p).log2+1 = (trim p).length := by omega
  rw [eq,← trim_value p,field_value]

def readValue (w : Word) : ℤ :=
  let n := value (firstWord w.tail.tail)
  if w.tail.headD false then -(n:ℤ) else (n:ℤ)

theorem read_literal (a : ℤ) : readValue (ExplicitFile.literal a).code = a := by
  simp only [readValue,ExplicitFile.literal,Formula.code,List.tail_cons,List.headD_cons,
    firstWord_pair,← conv,Bridge.Controller.value_field _ _ Nat.lt_log2_self]
  by_cases h : a < 0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

def restore (w : Word) : Word :=
  let m := trim (firstWord w.tail.tail)
  if decide (m = []) then signed 0 else w.tail.headD false :: m

theorem restore_poly : PolyTime restore := by
  have p := trim_polyTime.comp (fp (tail_poly (tail_poly polyTime_id)))
  exact branch (eq_poly p (const_poly [])) (const_poly _) (prepend (head_poly (tail_poly polyTime_id)) p)

theorem restore_read (w : Word) : restore w = signed (readValue w) := by
  simp only [restore,readValue,decide_eq_true_eq,trim_eq_nil_iff]
  by_cases h : value (firstWord w.tail.tail) = 0
  · simp [h]
  have a : 0 < value (firstWord w.tail.tail) := by omega
  cases e : w.tail.headD false <;> simp [h,signed,a,trim_positive _ h]

def accept (w : Word) : Word := [decide (cell (restore w) = w)]

theorem accept_poly : PolyTime accept := eq_poly (cell_poly.comp restore_poly) polyTime_id

theorem accept_spec : Parses accept (fun a : ℤ => (ExplicitFile.literal a).code) := by
  intro w
  simp only [accept,List.headD_cons,decide_eq_true_eq,restore_read,cell_ok]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨a,h⟩ => by subst w; rw [read_literal]⟩

def check : Word → Word := Compile.ListCheck.check accept

theorem check_poly : PolyTime check := Compile.ListCheck.check_poly accept_poly

theorem check_spec : Parses check code := by
  have v : Parses (vector accept) (fun p : Triple => Binary.encodeVec (vectorOf p)) :=
    paired_ok accept_spec (paired_ok accept_spec accept_spec)
  have s : Parses (paired (vector accept) (vector accept)) (fun p : Sample => Binary.encodeSample (entry p)) :=
    paired_ok v v
  have same : code = Binary.pack (Binary.pack (fun p : Sample => Binary.encodeSample (entry p))) := by
    funext f
    simp only [code,embed,Binary.code,Binary.pack,List.map_map,Function.comp_def]
    rfl
  rw [same]
  exact many_ok (many_ok s)

#print axioms check_spec
#print axioms check_poly
#print axioms code_ofMesh
end ContinuousBlooming.Drawings.Integer
