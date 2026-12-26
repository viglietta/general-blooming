import SolverShellShiftTagCost
import SourceEmit

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

class Layout (A : Type) where
  all : List A
  word : A → Word
  unique : all.Nodup
  cover : ∀ i, i ∈ all

abbrev list (A : Type) [Layout A] : List A := Layout.all
abbrev code {A : Type} [Layout A] : A → Word := Layout.word

theorem nodup (A : Type) [Layout A] : (list A).Nodup := Layout.unique
theorem total {A : Type} [Layout A] (i : A) : i ∈ list A := Layout.cover i

variable {Ω : Type} {s : Ω → Word}

abbrev labels (A : Ω → Type) [∀ x, Layout (A x)] (x : Ω) : A x → Word := code

structure Listed (s : Ω → Word) (A : Ω → Type) [∀ x, Layout (A x)]
    [∀ x, SerialTag (A x)] : Prop where
  words : Computes s (fun x => encodeList ((list (A x)).map code))
  tags : Count (Computes.extend s (labels A)) (fun y => SerialTag.tag y.2)

instance (n : ℕ) : Layout (Fin n) :=
  ⟨List.finRange n,fun i => ones i.val,List.nodup_finRange _,fun _ => List.mem_finRange _⟩
instance : Layout Bool :=
  ⟨[false,true],fun b => [b],by simp,by intro i; cases i <;> simp⟩

instance : Layout Source.Port :=
  ⟨Source.Wire.ports,fun i => ones (SerialTag.tag i),Source.Wire.ports_unique,
   Source.Wire.ports_cover⟩
instance : Layout Source.Test :=
  ⟨Source.Wire.tests,fun i => ones (SerialTag.tag i),Source.Wire.tests_unique,
   Source.Wire.tests_cover⟩

theorem Listed.fin {n : Ω → ℕ} (h : Count s n) : Listed s (fun x => Fin (n x)) :=
  ⟨Computes.range h,Computes.inner s (labels (fun x => Fin (n x)))⟩

theorem Listed.port (s : Ω → Word) : Listed s (fun _ => Source.Port) :=
  ⟨Computes.const s _,Computes.inner s (labels (fun _ => Source.Port))⟩

theorem Listed.test (s : Ω → Word) : Listed s (fun _ => Source.Test) :=
  ⟨Computes.const s _,Computes.inner s (labels (fun _ => Source.Test))⟩

theorem Listed.bool (s : Ω → Word) : Listed s (fun _ => Bool) := by
  refine ⟨Computes.const s _,?_⟩
  have h := Computes.inner s (labels (fun _ => Bool))
  apply (h.choose (Computes.const _ [true]) (Computes.const _ [])).change
  rintro ⟨x,b⟩
  cases b <;> rfl

variable {A : Ω → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

theorem Listed.tag (a : Listed s A) {Y : Type} {u : Y → Word}
    (p : Y → Ω) (hs : Computes u (fun y => s (p y)))
    {i : ∀ y, A (p y)} (h : Computes u (fun y => code (i y))) :
    Count u (fun y => SerialTag.tag (i y)) :=
  a.tags.lift (fun y => ⟨p y,i y⟩) (hs.pair h)

theorem Listed.lift (a : Listed s A) {Y : Type} {u : Y → Word}
    (p : Y → Ω) (hs : Computes u (fun y => s (p y))) : Listed u (fun y => A (p y)) :=
  ⟨a.words.lift p hs,a.tag (fun z : Σ y, A (p y) => p z.1) (hs.weaken (labels (fun y => A (p y))))
    (i:=fun z => z.2) (Computes.inner u _)⟩

theorem Listed.rank (a : Listed s A) [∀ x, Fintype (A x)]
    {i : ∀ x, A x} (h : Computes s (fun x => code (i x))) :
    Count s (fun x => (SerialTag.rank (i x)).val) :=
  Count.dense (l:=fun x => list (A x)) (c:=labels A) (i:=i) a.words (fun _ => nodup _)
    (fun _ => total) a.tags (a.tag id (Computes.source s) (i:=i) h)

#print axioms Listed.rank
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
