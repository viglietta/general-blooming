import StripSocketWindow
import StripPositiveFolded

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane lift meet)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (tangentPlane carryPlanes makeSide normFactor axial lateral)
open SaddleMount.Strip (parameter fresh)
open scoped Classical
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 512

variable {m : ℕ} (J : SingleCut.Instance m) (j : ℕ)

def rawFace : Tile J → Plane := Sum.elim (fun _ => datum J) (fun b => (socket J b).b)

def rimRaw (i : Tile J) (k : ℕ) :=
  let l := nextId (sideCount J i) k
  let r := nextId (sideCount J i) l
  let p := label J i k
  face p (label J i l-p) (rawFace J i).1 (label J i r-p)

def innerWall (b : Blade J) (k : ℕ) :=
  carryPlanes (march J j (owner J b)) (fresh (parameter (accuracy J j)) (fixedBlade J j b)
    (tangentPlane (fixedBlade J j b) (rimRaw J (.inr b) k) (accuracy J j)))

def tipWall (b : Blade J) (p : Vec) :=
  let z := socket J b
  if z.p = p then wall J j b z.before (z.x-z.p) else wall J j b z.after (z.y-z.q)

def bladeWall (b : Blade J) (k : ℕ) :=
  if k = 1 then tipWall J j b (label J (.inr b) 1)
  else if k+1 = sideCount J (.inr b) then tipWall J j b (label J (.inr b) 0)
  else innerWall J j b k

def freeWall (i : Tile J) (k : ℕ) :=
  Sum.elim (fun t => band J j t (rimRaw J i k)) (fun b => bladeWall J j b k) i

def neighbor (i q : Tile J) := if q = i then parent J q else q

def sidePlane (i : Tile J) (k : ℕ) : Plane :=
  match linked J i k with
  | none => freeWall J j i k
  | some q => foldedPlane J j (neighbor J i q)

def vertexPoint (i : Tile J) (k : ℕ) : Vec :=
  meet (foldedPlane J j i) (sidePlane J j i (prevId (sideCount J i) k)) (sidePlane J j i k)

variable {J} {i q : Tile J} {k : ℕ}

theorem free_read (h : Free J i k) :
    sidePlane J j i k = freeWall J j i k := by
  rw [sidePlane,free_iff.mpr h]

theorem paired_read (h : (build J).link i q) :
    sidePlane J j i (sides J q).1 = foldedPlane J j q ∧
    sidePlane J j q (sides J q).2 = foldedPlane J j i := by
  obtain ⟨g,e⟩ := parent_iff.mp h
  have ne : q ≠ i := by
    intro z
    rw [←z] at e
    rcases q with (_|⟨d,l⟩)|b
    · exact g rfl
    · change Sum.inl (β:=Blade J) (DividerSpine.before d l) = .inl (some (d,l)) at e
      unfold DividerSpine.before at e
      split at e
      · cases e
      · have u := congrArg (fun p : Bool × Fin (groups J) => p.2.val)
          (Option.some.inj (Sum.inl.inj e))
        dsimp only at u
        omega
    · contradiction
  have r := (branch g).1
  rw [e] at r
  rw [sidePlane,sidePlane,linked_iff.mpr r,linked_iff.mpr (branch g).2]
  simp [neighbor,ne,e]

#print axioms paired_read
end PairedInteger.Strip.Topology
end
