import SolverTriangularSerialWingDesign
import SolverTriangularSerialWingConflict
import SolverWingWriter

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem arrange_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {a : ∀ x, Small (links (I x))}
    (u : Count s (fun x => (a x).val)) :
    Computes s (fun x => code (arrange (I x) (a x))) := by
  have r := Local.assignment_read (n:=fun x => links (I x) + 1) (i:=a)
    (a:=fun x => conflict (I x)) (fun x => room (I x))
    ((links_read h).add (Count.const s 1)) u (fun _ _ p q => test h ord p q)
  exact init_read h (i:=fun x => Local.assignment (room (I x)) (conflict (I x)) (a x)) r

theorem left_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {e : ∀ x, Edge (links (I x))}
    (u : Computes s (fun x => code (e x))) :
    Computes s (fun x => code ((plan (I x)).l (e x))) :=
  arrange_read h ord (a:=fun x => src (enough (I x)) (e x))
    (src_read (n:=fun x => links (I x)) (fun x => enough (I x)) (e:=e) u)

theorem right_read (h : Computes s (fun x => NCLWord.encode (I x)))
    {e : ∀ x, Edge (links (I x))} (u : Computes s (fun x => code (e x))) :
    Computes s (fun x => code ((plan (I x)).r (e x))) :=
  target_read h (j:=fun x => dst (e x)) (dst_read (n:=fun x => links (I x)) (e:=e) u)

variable {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}

theorem guard_read (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Policy (I x))
    (u : Computes s (fun x => code (i x))) (v : Computes s (fun x => code (j x))) :
    Flag s (fun x => guard (I x) (plan (I x)) (i x) (j x)) := by
  let t := labels (fun x => Edge (links (I x)))
  have a := h.weaken t
  have l := left_read a (fun y => ord y.1) (e:=fun y => y.2) (Computes.inner s t)
  have r := right_read a (e:=fun y => y.2) (Computes.inner s t)
  have b := (Serial.board a).1.same (i:=fun y => (plan (I y.1)).l y.2)
    (j:=fun y => i y.1) l (u.weaken t)
  have c := (Serial.board a).2.1.same (i:=fun y => (plan (I y.1)).r y.2)
    (j:=fun y => j y.1) r (v.weaken t)
  apply exists_read (edgeList (links_read h)) (fun x e =>
    (plan (I x)).l e = i x ∧ (plan (I x)).r e = j x)
  exact Flag.both b c

theorem occupied_read (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Policy (I x))
    (u : Computes s (fun x => code (i x))) (v : Computes s (fun x => code (j x))) :
    Flag s (fun x => occupied (I x) (plan (I x)) (i x) (j x)) :=
  (vacant_read h ord (i:=i) (j:=j) u v).neg.either (guard_read h ord (i:=i) (j:=j) u v)

#print axioms occupied_read

end TriangleTree.Comparisons.Wing
