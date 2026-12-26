import StripExactBase
import SolverPairedJoin
import SolverTriangularSerialParent

noncomputable section
namespace PairedInteger.Strip
open Complexity FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (wire sourceRadius explicit_scale)
open SaddleMount.EffectivePlane (lift)
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 512
abbrev Vec := SaddleMount.ExplicitNormal.V

def choose (x : ℝ) := if h : ∃ p : ℚ, (p:ℝ) = x then h.choose else (0:ℚ)
def retrieve (p : SaddleKin.V) : Vec := (choose p.x,choose p.y,choose p.z)
theorem choose_cast (x : ℚ) : choose (x:ℝ) = x := by
  have h : ∃ p : ℚ, (p:ℝ) = (x:ℝ) := ⟨x,rfl⟩
  rw [choose,dite_eq_left h]
  exact_mod_cast h.choose_spec

theorem recover (p : SaddleKin.V) (q : Vec) (e : lift q = SaddleKin.coords p) :
    retrieve p = q := by
  obtain ⟨a,b,c⟩ := q
  simp only [lift,SaddleKin.coords,Prod.mk.injEq] at e
  simp only [retrieve,←e.1,←e.2.1,←e.2.2,choose_cast]

variable {m : ℕ} (J : SingleCut.Instance m)
def label (i : Tile J) (k : ℕ) := retrieve (point J i k)
def sideCount (i : Tile J) := (view J i).size
def row (i : Tile J) := List.ofFn fun k : Fin (sideCount J i) => label J i k.val
theorem row_eq (i : Tile J) : List.ofFn (fun k : Fin (sideCount J i) => label J i k.val) = row J i := rfl
def parent (i : Tile J) := Serial.above (build J) i
def sides (i : Tile J) := Paired.codes (build J) (explicit_scale J) i
def header (i : Tile J) := pairWords (Serial.code i) (pairWords (Serial.code (parent J i))
  (pairWords (Bridge.Emit.ones (sides J i).1) (Bridge.Emit.ones (sides J i).2)))
def record (i : Tile J) := pairWords (header J i) (pack vcode (row J i))
def nominal := pack (record J) (Serial.list (Tile J))

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {t : ∀ x, Tile (I x)} {j : X → ℕ}

theorem table {b : X → ℕ} (g : X → ℕ → Vec) (e : Tally s b)
    (p : VecQ (Computes.extend s (Computes.num (n:=b))) (fun y => g y.1 y.2.val)) :
    Computes s (fun x => pack vcode (List.ofFn (fun i : Fin (b x) => g x i.val))) := by
  have m := packedRange (code:=vcode) e (fun x j => g x j.val) p
  simpa only [PathList.range_eq] using m

namespace Start
variable (a : Start s I) (u : Computes s (fun x => Serial.code (t x)))
include a u

theorem size : Tally s (fun x => sideCount (I x) (t x)) :=
  (tileShape a (fun x => Serial.ordered (I x)) (fun x => explicit_scale (I x))
    (fun x => initial (I x)) a.oldRadius a.oldDepth (t:=t) u).size

theorem coords (h : Tally s j) :
    VecQ s (fun x => label (I x) (t x) (j x)) ∧
    ∀ x, SaddleMount.EffectivePlane.lift (label (I x) (t x) (j x)) = SaddleKin.coords (point (I x) (t x) (j x)) := by
  obtain ⟨q,e,b⟩ := (a.tile (t:=t) u h).vector
  have y (x) : label (I x) (t x) (j x) = q x := recover _ _ (b x)
  exact ⟨e.change (fun x => congrArg vcode (y x).symm),fun x => by rw [y]; exact b x⟩

attribute [local irreducible] sideCount label

theorem cornersAux {f : X → ℕ} (v : Tally s f) :
    Computes s (fun x => pack vcode (List.ofFn (fun k : Fin (f x) => label (I x) (t x) k.val))) := by
  apply table (fun x => label (I x) (t x)) v
  exact (coords (s:=Computes.extend s (Computes.num (n:=f)))
    (I:=fun y => I y.1) (t:=fun y => t y.1) (j:=fun y => y.2.val)
    (a.lift Sigma.fst (Computes.outer s (Computes.num (n:=f))))
    (u.weaken (Computes.num (n:=f))) (Computes.inner s (Computes.num (n:=f)))).1

theorem corners : Computes s (fun x => pack vcode (PairedInteger.Strip.row (I x) (t x))) := by
  have z := a.cornersAux (t:=t) u (a.size (t:=t) u)
  exact z.change (fun x => congrArg (pack vcode) (row_eq (I x) (t x)))

theorem outlineData : Computes s (fun x => record (I x) (t x)) := by
  have p := Paired.tile_codes a (fun x => Serial.ordered (I x)) (fun x => explicit_scale (I x))
    a.oldRadius (j:=t) u
  have z := Serial.aboveCode a (fun x => Serial.ordered (I x)) (j:=t) u
  exact (u.pair (z.pair (p.one.pair p.two))).pair (a.corners (t:=t) u)

omit u in
theorem file : Computes s (fun x => nominal (I x)) := by
  let c := Serial.labels (fun x => Tile (I x))
  have d := a.lift Sigma.fst (Computes.outer s c)
  exact encodeMap (c:=c) (fun x => record (I x)) (Serial.tiles a).words
    (d.outlineData (t:=fun y => y.2) (Computes.inner s c))

end Start

theorem label_spec (i : Tile J) (k : ℕ) :
    lift (label J i k) = (build J).spatial (explicit_scale J) (initial J) i ((view J i).atNum k) := by
  let w : Unit → Word := fun _ => []
  have h : Start w (fun _ => J) := Computes.const _ _
  exact ((h.coords (t:=fun _ => i) (Computes.const _ _) (Tally.const w k)).2 ()).trans
    (point_spec J i k)

theorem program : ∃ f : Word → Word, PolyTime f ∧ ∀ {m : ℕ} (J : SingleCut.Instance m),
    f (Bridge.NCLWord.encode J) = nominal J := by
  let w := fun x : Σ m, SingleCut.Instance m => Bridge.NCLWord.encode x.2
  have h : Start w (fun i => i.2) := Computes.source _
  obtain ⟨f,p,e⟩ := h.file
  exact ⟨f,p,fun {m} J => e ⟨m,J⟩⟩

#print axioms label_spec
#print axioms program
end PairedInteger.Strip
end
