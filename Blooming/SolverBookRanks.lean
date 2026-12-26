import SolverBookTrack
import SolverWingMoments

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

variable {E X L R : Type} [Fintype E] {n : ℕ} {r s : ℝ}

def ranked (e : X ≃ Fin n) (pick : E → X) (p : E → ℝ)
    (onto : Function.Surjective pick) (pos : ∀ j, 0 < p j) (total : ∑ j, p j = 1) :
    Incidence E n where
  rank j := (e (pick j)).val
  p := p
  pos := pos
  total := total
  valid _ := (e _).isLt
  cover i h := by
    obtain ⟨x,g⟩ := e.surjective ⟨i,h⟩
    obtain ⟨j,t⟩ := onto x
    exact ⟨j,by rw [t,g]⟩

def left (G : Guards E L R) (e : L ≃ Fin n) :=
  ranked e G.l G.p (fun i => (Balance.has_edge G).elim fun j =>
    Balance.left_onto G i (G.r j)) (fun j => G.pos.trans_le (G.floor j)) G.mass

def right (G : Guards E L R) (e : R ≃ Fin n) :=
  ranked e G.r G.p (fun i => (Balance.has_edge G).elim fun j =>
    Balance.right_onto G (G.l j) i) (fun j => G.pos.trans_le (G.floor j)) G.mass

theorem ranked_mass [DecidableEq X] (e : X ≃ Fin n) (pick : E → X)
    (p : E → ℝ) (i : X) :
    mass p (fun j => (e (pick j)).val) (e i).val = Balance.weights p pick i := by
  apply sum_congr rfl
  intro j _
  have h : (e (pick j)).val = (e i).val ↔ pick j = i :=
    ⟨fun t => e.injective (Fin.ext t),fun t => by rw [t]⟩
  simp only [h]

variable [DecidableEq X] (e : X ≃ Fin n) (G : Incidence E n)
    (S : Space r n) (a : s*s = 1)

def station (e : X ≃ Fin n) (G : Incidence E n) (r s : ℝ) : Balance.Stations X where
  atX i := interceptAt r s (e i).val
  w i := mass G.p G.rank (e i).val
  pos i := G.positive (e i).isLt

open Balance.Zigzag

theorem chord_mean (j : Cut n) :
    (G.track S a).intercept (start j) (stop j) =
      (station e G r s).mean (pull e (whole j)) := by
  obtain ⟨l,k,h⟩ := order j
  rw [Balance.Chain.intercept_mean _ (l.trans k).le,Balance.Stations.mean,Balance.Stations.mass]
  congr 1
  · exact sum_blocks e h _ _ (fun _ => rfl)
  · exact sum_blocks e h _ _ (fun _ => rfl)

#print axioms ranked_mass
#print axioms chord_mean
end TriangleTree.Book.Attach
