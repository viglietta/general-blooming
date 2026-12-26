import SolverShellShiftBladePick
import SolverShellShiftChoices
import SolverShellShiftStrip

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {r : Ω → ℝ} {J : Ω → Type} {D : ∀ x, Strip (r x) (J x)}
    {j k : ∀ x, J x} {c : Ω → Bool}

structure CellData (s : Ω → Word) {r : Ω → ℝ} {J : Ω → Type} (D : ∀ x, Strip (r x) (J x))
    (j : ∀ x, J x) : Prop where
  raw : StripData s D j
  site : ∃ m : Ω → ℕ, Count s m ∧ ∀ x, (D x).site (j x) = m x
  live : Flag s (fun x => j x ∈ (D x).active)
  thin : Flag s (fun x => (D x).short (j x))

namespace CellData

theorem eligible (a : CellData s D j) :
    Flag s (fun x => j x ∈ (D x).eligible) :=
  (a.live.both a.thin).iff fun _ => Finset.mem_filter.symm

theorem lt (a : CellData s D j) (b : CellData s D k) :
    Flag s (fun x => (D x).site (j x) < (D x).site (k x)) := by
  obtain ⟨_,ha,u⟩ := a.site
  obtain ⟨_,hb,v⟩ := b.site
  exact (Flag.lt ha hb).iff fun x => by rw [u,v,Nat.cast_lt]

theorem eq (a : CellData s D j) (b : CellData s D k) :
    Flag s (fun x => (D x).site (j x) = (D x).site (k x)) := by
  obtain ⟨_,ha,u⟩ := a.site
  obtain ⟨_,hb,v⟩ := b.site
  exact (Flag.eq ha hb).iff fun x => by rw [u,v,Nat.cast_inj]

theorem outranks (a : CellData s D j) (b : CellData s D k) (h : Computes s (fun x => [c x])) :
    Flag s (fun x => (D x).outranks (c x) (k x) (j x)) :=
  (((Flag.bit h).both (a.lt b)).either ((Flag.off h).both (b.lt a))).iff fun x =>
    by cases c x <;> simp [Strip.outranks]

end CellData

variable [∀ x, Fintype (J x)] [∀ x, Serial.Layout (J x)] [∀ x, SerialTag (J x)]

structure BladeData (s : Ω → Word) {r : Ω → ℝ} {J : Ω → Type}
    [∀ x, Serial.Layout (J x)] [∀ x, SerialTag (J x)] (D : ∀ x, Strip (r x) (J x)) : Prop where
  rail : RailData s (r:=r) (fun x => (D x).toRail)
  sign : Flag s (fun x => (D x).s = 1)
  ls : Serial.Listed s J
  cell : ∀ {Y : Type} {u : Y → Word} (f : Y → Ω), Computes u (fun y => s (f y)) →
    ∀ j : ∀ y, J (f y), Computes u (fun y => Serial.code (j y)) →
    CellData u (fun y => D (f y)) j

namespace BladeData
variable (a : BladeData s D)
include a

omit [∀ x, Fintype (J x)] in
theorem lift {Y : Type} {u : Y → Word} (f : Y → Ω)
    (g : Computes u (fun y => s (f y))) : BladeData u (fun y => D (f y)) :=
  ⟨⟨a.rail.radius.lift f g,a.rail.sign.lift f g,a.rail.idx.lift f g,
    a.rail.offset.lift f g,a.rail.slope.lift f g,a.rail.center.lift f g⟩,
    a.sign.lift f g,a.ls.lift f g,
    fun b h j e => a.cell (fun z => f (b z)) (g.lift b h) j e⟩

theorem size : Count s (fun x => (D x).active.card) := by
  have h := a.cell Sigma.fst (Computes.outer s (Serial.labels J)) (fun y => y.2)
    (Computes.inner s (Serial.labels J))
  apply (Flag.sum a.ls (F:=fun x t => t ∈ (D x).active) h.live).change
  intro x
  dsimp only
  rw [← Finset.sum_filter]
  simp

theorem compress (d : Computes s (fun x => Serial.code (j x))) (h : Computes s (fun x => [c x])) :
    Flag s (fun x => (D x).compress (j x) (c x)) := by
  have t := a.cell id (Computes.source s) j d
  have t' := a.cell Sigma.fst (Computes.outer s (Serial.labels J)) (fun y => j y.1)
    (d.weaken (Serial.labels J))
  have e := a.cell Sigma.fst (Computes.outer s (Serial.labels J)) (fun y => y.2)
    (Computes.inner s (Serial.labels J))
  have B := e.eligible.both (t'.outranks e (h.weaken (Serial.labels J)))
  exact (Flag.lt (Count.const s 5) a.size).both (t.eligible.both (Flag.absent a.ls
    (F:=fun x k => k ∈ (D x).eligible ∧ (D x).outranks (c x) k (j x)) B))

theorem keep (d : Computes s (fun x => Serial.code (j x))) (h : Computes s (fun x => [c x])) :
    Flag s (fun x => (D x).keep (j x) (c x)) := by
  have w : Computes s (fun x => [!c x]) :=
    (h.choose (Computes.const _ [false]) (Computes.const _ [true])).change fun x =>
      by cases c x <;> rfl
  exact (a.cell id (Computes.source s) j d).live.both (a.compress (j:=j) d w).neg

theorem sampleAt (d : Computes s (fun x => Serial.code (j x))) (h : Computes s (fun x => [c x])) :
    PointData s (fun x => (D x).sampleAt (j x) (c x)) := by
  have t := (a.cell id (Computes.source s) j d).raw
  exact PointData.branch (a.compress (j:=j) d h)
    (PointData.branch (Flag.bit h) t.last t.first)
    (PointData.branch (Flag.bit h) t.right t.left)

#print axioms sampleAt
end BladeData
end FreeNet.Distributed.Twelve.ShellScale.Code
