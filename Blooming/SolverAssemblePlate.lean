import SolverPairedLabels
import SolverPairedMaterial

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {μ t : ℝ} {A : Plate μ t} {n : ℕ}
variable (e : Fin n ≃ A.Edge)

def rim (i : Fin n) : Option A.Face :=
  if p : 0 < (A.K (e i)).shift then some (.strip (e i) p) else none

def faces : List A.Face := .front :: .back :: (List.finRange n).filterMap (rim e)

theorem rim_eq {i : Fin n} {a : A.Face} (h : a ∈ rim e i) :
    ∃ p, a = .strip (e i) p := by
  unfold rim at h
  split at h
  · rename_i p
    exact ⟨p,(Option.some.inj (Option.mem_def.mp h)).symm⟩
  · simp at h

theorem unique : (faces e).Nodup := by
  have u : ((List.finRange n).filterMap (rim e)).Nodup := by
    apply List.Nodup.filterMap _ (List.nodup_finRange n)
    intro a b l x y
    obtain ⟨p,rfl⟩ := rim_eq e x
    obtain ⟨q,eq⟩ := rim_eq e y
    exact e.injective (Plate.Face.strip.inj eq)
  rw [faces,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,u⟩
  · rw [List.mem_cons]
    rintro (h|h)
    · cases h
    obtain ⟨i,_,h⟩ := List.mem_filterMap.mp h
    obtain ⟨_,eq⟩ := rim_eq e (a:=.front) h
    cases eq
  · intro h
    obtain ⟨i,_,h⟩ := List.mem_filterMap.mp h
    obtain ⟨_,eq⟩ := rim_eq e (a:=.back) h
    cases eq

theorem covered (a : A.Face) : a ∈ faces e := by
  cases a with
  | front => simp [faces]
  | back => simp [faces]
  | strip i p =>
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filterMap.mpr ?_))
    exact ⟨e.symm i,List.mem_finRange _,by simp [rim,p]⟩

def keys : (l : A.Face) → List (Key l)
  | .front => (List.finRange n).map fun i => .front (e i)
  | .back => (List.finRange n).map fun i => .back (e i)
  | .strip j h => Key.enum (.strip j h)

theorem allKeys {a : A.Face} (j : Key a) : j ∈ keys e a := by
  cases j with
  | front i | back i => exact List.mem_map.mpr ⟨e.symm i,List.mem_finRange _,by simp⟩
  | strip _ _ _ _ => exact Key.listed _

#print axioms unique
#print axioms covered
#print axioms allKeys
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
