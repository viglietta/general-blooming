import WeldPath
import WeldValidShape
import ConvexUnfolding.Machines.RegisteredBitDecision
noncomputable section
namespace Welded
open SaddleShell FiniteDrawing SaddleShell.DividerMotion SaddleShell.ActualFaces
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}
variable {f : X → File}
variable {i j : ∀ x, Rows (f x)}

open Set

theorem retained_cost (h : FileRead s f) (a : Index s i) (b : Index s j) :
    Flag s (fun x => retained (f x) (i x) (j x)) := by
  refine Flag.both (Flag.eq (overlap (folded h a) (folded h b)) (Count.const _ 2))
    ((hingeTest h a b).both ?_)
  have l := RowFile.row (f:=f) (i:=i) h a
  have r := RowFile.row (f:=f) (i:=j) h b
  apply l.all (fun x p => ∀ q ∈ solid (f x) (j x), sqDist p.1 q.1 = sqDist p.2 q.2)
  intro Y t g c p v _
  apply (r.lift c).all (fun y q => sqDist (p y).1 q.1 = sqDist (p y).2 q.2)
  intro Z u k e q w _
  have d := v.lift e
  exact (d.1.distance w.1).eq (d.2.distance w.2)

theorem pair_cost (h : FileRead s f) (a : Index s i) (b : Index s j) :
    Flag s (fun x => i x ≠ j x → pairTest (f x) (i x) (j x)) := by
  have p := (RowFile.row (f:=f) (i:=i) h a).side false
  have q := (RowFile.row (f:=f) (i:=j) h b).side false
  have r := (RowFile.row (f:=f) (i:=i) h a).side true
  have u := (RowFile.row (f:=f) (i:=j) h b).side true
  have t := implies (seam_cost (f:=f) (i:=i) (j:=j) h a b) (retained_cost h a b)
  have second : Can s (fun x => ProperFace (polygon (solid (f x)) (j x))
      (polygon (solid (f x)) (i x) ∩ polygon (solid (f x)) (j x))) := by
    apply (q.proper p).change
    intro x
    rw [inter_comm (polygon (solid (f x)) (i x))]
    rfl
  exact implies (indices a b).neg ((p.proper q).both (second.both
    ((p.cover q (p.inter q)).both ((r.cover u (r.inter u)).both t))))

theorem valid_read (h : FileRead s f) :
    Flag s (fun x => Valid (f x)) := by
  have a := rowsTest .general h
  have b := every (rows h) (fun x i => localCell (solid (f x)) i) (by
    intro Y t v i c r
    exact row_local (i:=i) (fileLift h v c) r)
  have c := everywhere (rows h) (fun x i j => i ≠ j → pairTest (f x) i j) (by
    intro Y t v i j k u w
    exact pair_cost (i:=i) (j:=j) (fileLift h v k) u w)
  apply (a.both (b.both (c.both ((sphereTest h).both ((linksTest h).both (netTest h)))))).iff
  intro x
  constructor
  · rintro ⟨l,m,u,d,r,w⟩
    exact ⟨l,m,fun i j e => pair_iff _ m e (u i j e),
      fun i j e => (u i j e).2.2.2.1, fun i j v => (u i j v.1.1).2.2.2.2 v,d,r,w⟩
  intro g
  refine ⟨g.listed,g.cells,?_,g.closed,g.links,g.net⟩
  intro i j e
  have t := g.exactJoint i j e
  exact ⟨t.1,t.2.1,folded_cover t,g.developed i j e,g.welded i j⟩

theorem valid_cost : Flag code Valid :=
  valid_read (f:=id) (Computes.source code)

def accepted : Language := fun w => ∃ g : File, code g = w ∧ Valid g

theorem on_file (g : File) : accepted (code g) ↔ Valid g := by
  constructor
  · rintro ⟨q,e,h⟩
    exact code_injective e ▸ h
  exact fun h => ⟨g,rfl,h⟩

open Bridge.GateInit (bool_poly)
open ConvexUnfolding.SectionF.RegisteredBitDecision (inP_of_bit)

theorem verifier : ∃ p : Word → Word, PolyTime p ∧ ∀ w, accepted w ↔ (p w).headD false = true := by
  obtain ⟨v,a,e⟩ := valid_cost.run
  refine ⟨_,bool_poly (· && ·) check_poly a,fun w => ?_⟩
  simp only [List.headD_cons,Bool.and_eq_true]
  rw [check_spec w]
  constructor
  · rintro ⟨g,rfl,h⟩
    exact ⟨⟨g,rfl⟩,by rw [e]; simpa using h⟩
  rintro ⟨⟨g,rfl⟩,u⟩
  exact ⟨g,rfl,by simpa [e] using u⟩

theorem recognition : InP accepted := by
  obtain ⟨p,h,v⟩ := verifier
  exact inP_of_bit p h _ v

open Bridge.GateInit (cond_poly const_poly)
open Bridge.TapeSpace (InPSPACE of_reduction)

def problem (r : ContactPolicy) (b : Bool) : Language :=
  fun w => ∃ g : File, code g = w ∧ Valid g ∧ possible g r b

theorem decision (r : ContactPolicy) (b : Bool) (g : File) :
    problem r b (code g) ↔ Valid g ∧ possible g r b := by
  constructor
  · rintro ⟨q,e,h⟩
    exact code_injective e ▸ h
  exact fun h => ⟨g,rfl,h⟩

theorem rejects_malformed (r : ContactPolicy) (b : Bool) (w : Word)
    (h : ¬ ∃ g : File, code g = w) : ¬problem r b w := by
  rintro ⟨g,c,_⟩
  exact h ⟨g,c⟩

theorem rejects_invalid (r : ContactPolicy) (b : Bool) {g : File} (h : ¬Valid g) :
    ¬problem r b (code g) := fun m => h ((decision r b g).mp m).1

theorem validated (r : ContactPolicy) (b : Bool)
    (cost : InPSPACE (fun w => ∃ g : File, code g = w ∧ possible g r b)) :
    InPSPACE (problem r b) := by
  obtain ⟨p,h,v⟩ := verifier
  refine of_reduction cost ⟨_,cond_poly h polyTime_id (const_poly [true]),?_⟩
  intro w
  have a : ¬ ∃ g : File, code g = [true] ∧ possible g r b := by
    rintro ⟨g,c,M,_,l⟩
    exact reject r b ((syntax_iff [true] r b).mp ⟨g,c,M,l⟩).2
  have e : problem r b w ↔ accepted w ∧ (∃ g : File, code g = w ∧ possible g r b) := by
    constructor
    · rintro ⟨g,c,u,j⟩
      exact ⟨⟨g,c,u⟩,g,c,j⟩
    rintro ⟨⟨g,rfl,u⟩,q,t,j⟩
    obtain rfl := code_injective t
    exact ⟨_,rfl,u,j⟩
  rw [e,v]
  split <;> simp_all

#print axioms validated
#print axioms recognition
#print axioms valid_of_legal
end Welded
end
