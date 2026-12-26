import GateCount
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

variable {f : X → File}

variable {i j : ∀ x, Faces (f x)}

variable {k : ∀ x, Faces (f x)}

theorem common_iff {α : Type} {D : Data α} {a b c : α} :
    common D a b = common D a c ↔
    ∀ p ∈ corners D a, (p ∈ corners D b ↔ p ∈ corners D c) := by
  constructor
  · intro e p h
    have q : p ∈ common D a b ↔ p ∈ common D a c := by rw [e]
    simpa [common,h] using q
  intro h
  ext p
  by_cases e : p ∈ corners D a
  · simp [common,e,h p e]
  simp [common,e]

theorem compareSides (h : FileRead s f) (a : Index s i) (b : Index s j) (c : Index s k) :
    Flag s (fun x => common (solid (f x)) (i x) (j x) = common (solid (f x)) (i x) (k x)) := by
  simp_rw [common_iff]
  apply (folded h a).all
  intro Y t v p r d
  have l := has ((folded h b).lift v r) d
  have u := has ((folded h c).lift v r) d
  exact ((implies l u).both (implies u l)).iff fun _ => iff_iff_implies_and_implies.symm

theorem twiceTest (h : FileRead s f) (a : Index s i) :
    Flag s (fun x => ∀ p ∈ corners (solid (f x)) (i x),
      (star (solid (f x)) (i x) p).card = 2) := by
  apply (folded h a).all
  intro Y t v p c r
  exact Flag.eq (starTest (fileLift h v c) (indexLift a v c) r) (Count.const _ 2)

def SidePairs {α : Type} (D : Data α) (i j k : α) :=
  joint D i j → joint D i k → common D i j = common D i k → j = k

theorem sidePairsTest (h : FileRead s f) (a : Index s i) (b : Index s j) (c : Index s k) :
    Flag s (fun x => SidePairs (solid (f x)) (i x) (j x) (k x)) :=
  implies (jointTest h a b) (implies (jointTest h a c)
    (implies (compareSides h a b c) (indices b c)))

theorem sphereTest (h : FileRead s f) : Flag s (fun x => Sphere (solid (f x))) := by
  have u := rows h
  have r := every u (fun x i => ∀ p ∈ corners (solid (f x)) i,
    (star (solid (f x)) i p).card = 2) (fun v _ c a => twiceTest (fileLift h v c) a)
  have z := every u (fun x i => ∀ j k, SidePairs (solid (f x)) i j k) (by
    intro Y t v i c a
    apply every (rows (fileLift h v c))
    intro Z o w j e b
    have d := fileLift (fileLift h v c) w e
    apply every (rows d)
    intro W y l k g m
    exact sidePairsTest (fileLift d l g) (indexLift (indexLift a w e) l g) (indexLift b l g) m)
  have k := total u (fun x i => (corners (solid (f x)) i).card)
    (fun v _ c a => (folded (fileLift h v c) a).card sameSpot)
  have v := Flag.eq (PairedInteger.Tally.mul (Count.const s 2) (Count.add (nodesTest h) u))
    (Count.add k (Count.const s 4))
  apply (r.both (z.both v)).iff
  intro x
  constructor
  · rintro ⟨e,b,g⟩
    exact ⟨e,b,by rw [Fintype.card_fin]; exact g⟩
  intro w
  exact ⟨w.twice,w.pairs,by simpa only [Fintype.card_fin] using w.euler⟩

#print axioms sphereTest
end ContinuousBlooming.Drawings.Integer.Gate
end
