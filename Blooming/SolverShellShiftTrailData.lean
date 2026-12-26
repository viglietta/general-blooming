import SolverShellShiftChoices
import SolverShellShiftLoop
import SolverShellShiftShape

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerSpine SaddlePolygon SaddlePolygon.Boundary
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 300000

variable {Ω : Type} {s : Ω → Word} {L R : Ω → Trail} {a b : Ω → Point}
    {F : Ω → Prop} [DecidablePred F]

theorem PointData.rewrite (u : PointData s a) (h : ∀ x, a x = b x) : PointData s b :=
  (funext h) ▸ u

structure TrailData (s : Ω → Word) (L : Ω → Trail) : Prop where
  length : Count s (fun x => (L x).steps)
  position : ∀ j : Ω → ℕ, Count s j → PointData s (fun x => (L x).pt (j x))

namespace TrailData

theorem one (u : PointData s a) : TrailData s (fun x => Trail.single (a x)) :=
  ⟨Count.const s 0,fun _ _ => u⟩

theorem pair (u : PointData s a) (v : PointData s b) : TrailData s (fun x => Trail.pair (a x) (b x)) :=
  ⟨Count.const s 1,fun _ p => PointData.branch (Flag.eq p (Count.const s 0)) u v⟩

theorem join (u : TrailData s L) (v : TrailData s R) :
    TrailData s (fun x => (L x).join (R x)) := by
  have k := Count.add u.length (Count.const _ 1)
  refine ⟨Count.add k v.length,fun j t => ?_⟩
  have e : Flag s (fun x => j x ≤ (L x).steps) := (Flag.lt t k).iff fun _ => Nat.lt_succ_iff
  exact PointData.branch e (u.position j t) (v.position _ (Count.sub t k))

theorem rev (u : TrailData s L) : TrailData s (fun x => (L x).rev) :=
  ⟨u.length,fun _ t => u.position _ (Count.sub u.length t)⟩

theorem branch (t : Flag s F) (u : TrailData s L) (v : TrailData s R) :
    TrailData s (fun x => if F x then L x else R x) := by
  constructor
  · exact (Count.branch t.run u.length v.length).change fun x => by
      dsimp only
      split <;> rfl
  intro j h
  exact (PointData.branch t (u.position j h) (v.position j h)).rewrite fun _ => by
    split <;> rfl

theorem wrap (u : TrailData s L) (v : PointData s a) {j : Ω → ℕ} (t : Count s j) :
    PointData s (fun x => Trail.Loop.wrap (a x) (L x) (j x)) :=
  PointData.branch (Flag.eq t (Count.const s 0)) v
    (u.position _ (Count.sub t (Count.const s 1)))

variable {K : Ω → Set Point} {P : ∀ x, Outline (K x)} {i : ∀ x, (P x).Vertex}

theorem loop (z : ∀ x, Trail.Loop (P x) (a x) (L x))
    (e : ∀ x, i x = (z x).start)
    (data : ∀ {Y : Type} {u : Y → Word} (f : Y → Ω), Computes u (fun y => s (f y)) →
      PointData u (fun y => a (f y)) ∧ TrailData u (fun y => L (f y))) :
    ShapeData s P i := by
  have w : i = fun x => (z x).start := funext e
  subst i
  let c := Computes.num (n:=fun x => (P x).n (z x).start+1)
  have d := (data id (Computes.source s)).2.length
  have t := data Sigma.fst (Computes.outer s c)
  exact ⟨(Count.add d (Count.const s 2)).change fun x =>
    congrArg Bridge.Emit.ones (z x).period.symm,
    (t.2.wrap t.1 (j:=fun y => y.2.val) (Computes.inner s c)).rewrite fun y =>
      ((z y.1).label y.2).symm⟩

#print axioms loop
end TrailData
end FreeNet.Distributed.Twelve.ShellScale.Code
