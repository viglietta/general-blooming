import GridIndexedVertices
import GridIndexedQuery
import SolverBookAddressSew

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Short.Writer
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Complexity ConvexUnfolding PairedInteger PairedInteger.PathList
open scoped Classical
set_option maxHeartbeats 210000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (code Listed)
open Blade.Joint (Corner)
open Bridge.GateInit
open Development
open Bridge
variable {X : Type} {s : X → Word}

def enumeration (D : Type) [Fintype D] [SerialTag D] : D ≃ Fin (Fintype.card D) :=
  Equiv.ofBijective SerialTag.rank
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨SerialTag.rank_inj,by simp⟩)

theorem just_one {D : Type} (a : D) (u : D → Word) {l : List D}
    (r : l.Nodup) (m : a ∈ l) :
    l.flatMap (fun i => if i = a then u i else []) = u a := by
  have none {t : List D} (b : a ∉ t) :
      t.flatMap (fun i => if i = a then u i else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    rintro i k
    rw [ite_eq_right (fun e : i = a => b (e ▸ k))]
  induction l with
  | nil => simp at m
  | cons d l ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp r
    rw [List.flatMap_cons]
    by_cases e : d = a
    · subst d; rw [none p,ite_eq_left rfl,List.append_nil]
    rw [ite_eq_right e,List.nil_append]
    exact ih q ((List.mem_cons.mp m).resolve_left (Ne.symm e))

variable {D : X → Type} [∀ x, Serial.Layout (D x)] [∀ x, SerialTag (D x)] [∀ x, Fintype (D x)]

theorem address_lookup (l : Listed s D) {i : ∀ x, D x} {u : ∀ x, D x → Word}
    (a : Tally s (fun x => (enumeration (D x) (i x)).val))
    (b : Computes (Computes.extend s (Serial.labels D)) (fun y => u y.1 y.2)) :
    Computes s (fun x => u x (i x)) := by
  let c := Serial.labels D
  have t := l.lift (fun y : Sigma D => y.1) (Computes.outer s c)
  have d := t.rank (i:=fun y => y.2) (Computes.inner s c)
  have eq := Serial.sameNat d (a.weaken c)
  apply (Computes.many (l:=fun x => Serial.list (D x)) (c:=c)
    (fun x j => if j = i x then u x j else []) l.words ?_).change
  · exact fun x => just_one _ _ (Serial.nodup _) (Serial.total _)
  apply (eq.choose b (Computes.const _ [])).change
  rintro ⟨x,j⟩
  simp only [List.headD_cons,decide_eq_true_eq,enumeration,Equiv.ofBijective_apply,
    Fin.val_inj,SerialTag.rank_inj.eq_iff]

theorem map_of {D : Type} {n : ℕ} (u : Fin n → D) :
    (List.finRange n).map u = List.ofFn u := by
  apply List.ext_getElem <;> simp

theorem sorted_table (l : Listed s D) {u : ∀ x, D x → V}
    (a : VecQ (Computes.extend s (Serial.labels D)) (fun y => u y.1 y.2)) :
    Table s (n:=fun x => Fintype.card (D x)) (fun x => u x ∘ (enumeration (D x)).symm) := by
  let n := fun x => Fintype.card (D x)
  let idx := Computes.num (n:=n)
  let g := fun y : Sigma (fun x => Fin (n x)) => y.1
  let c := Serial.labels (fun y => D (g y))
  let e := fun y : Sigma (fun y => D (g y)) => (⟨g y.1,y.2⟩ : Sigma D)
  have b : Tally s n := l.card
  have f := l.lift g (Computes.outer s idx)
  have p := ((Computes.outer s idx).weaken c).pair (Computes.inner (Computes.extend s idx) c)
  have r := a.lift e p
  have j : Tally (Computes.extend s idx)
      (fun y => (enumeration (D y.1) ((enumeration (D y.1)).symm y.2)).val) := by
    simp only [Equiv.apply_symm_apply]
    exact Computes.inner s idx
  have q := address_lookup f (i:=fun y => (enumeration (D y.1)).symm y.2)
    (u:=fun y j => vcode (u y.1 j)) j r
  apply (each (f:=idx) (l:=fun x => List.finRange (n x)) (j:=fun _ => vcode)
    (fun x => u x ∘ (enumeration (D x)).symm) b.range q).change
  intro x
  exact congrArg (FiniteDrawing.Binary.pack vcode) (map_of (u x ∘ (enumeration (D x)).symm))

#print axioms sorted_table
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
