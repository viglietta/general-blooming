import StripTopologyPhysical
import LengthBridge
import SolverShellShiftCharts
import SolverShellShiftClear

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set Complexity SaddleShell
open SaddleMount.EffectivePlane (lift)
open FiniteDrawing.Binary (pack)

theorem entry_length {α : Type} {a : α} {l : List α} (c : α → Word) (h : a ∈ l) :
    (c a).length ≤ (pack c l).length := by
  induction l with
  | nil => cases h
  | cons i l ih =>
    change _ ≤ (pairWords (c i) (pack c l)).length
    rw [pairWords_length]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

variable (J)

def digitsNeeded := (nominal J).length

theorem label_height (i : Tile J) (k : Fin (sideCount J i)) :
    ShellScale.Rational.TripleCost (digitsNeeded J) (lift (label J i k)) := by
  have a := entry_length (record J) (Serial.total i)
  have e : label J i k ∈ row J i := List.mem_ofFn.mpr ⟨k,rfl⟩
  have b := entry_length vcode e
  change (record J i).length ≤ digitsNeeded J at a
  rw [record,pairWords_length] at a
  exact v_height (x:=label J i k) (k:=digitsNeeded J) (by omega)

theorem vertices_height (i : Tile J) :
    ShellScale.Local.Vertices (digitsNeeded J) ((build J).sheet (explicit_scale J) (initial J) i) := by
  intro v
  obtain ⟨n,e⟩ := rim_ordinal (build J) (explicit_scale J) (initial J) i v
  have b := label_height J i ⟨_,n⟩
  rw [label_spec] at b
  rw [Scheme.world_eq,←show (build J).spatial (explicit_scale J) (initial J) i
      ((view J i).atNum _) = (build J).spatial (explicit_scale J) (initial J) i v.val
    from congrArg Prod.fst e]
  exact b

def gapBits := ShellScale.Local.gapBits (60*digitsNeeded J+80)

def faceSet (q : Blade J → ℝ) (i : Tile J) :=
  ((build J).panelAt (explicit_scale J) q i).front

def bridgeSet := ((build J).base (explicit_scale J) none).foot ((build J).spare (explicit_scale J))

theorem chart {i : Tile J} {P : Point} (h : P ∈ faceSet J (initial J) i) :
    ShellScale.Local.Chart (60*digitsNeeded J+80) (faceSet J (initial J) i) P := by
  let A := (build J).sheet (explicit_scale J) (initial J) i
  have he : faceSet J (initial J) i = A.world '' A.region := Set.ext A.front
  rw [he] at h ⊢
  obtain ⟨x,hx,rfl⟩ := h
  exact ShellScale.Local.still (vertices_height J i) hx

theorem based_gap {n : ℕ} (p : ∀ i P, P ∈ faceSet J (initial J) i → ShellScale.Local.Chart n (faceSet J (initial J) i) P) :
    (build J).Gap (explicit_scale J) (ShellScale.tiny (ShellScale.Local.gapBits n)) (rest J) (initial J) := by
  let S := explicit_scale J
  let Z := build J
  have g := Front.start_stage Z S
  refine ⟨ShellScale.tiny_pos (ShellScale.Local.gapBits n),?_,?_⟩
  · intro i j ne f r x hx y hy
    rw [Scheme.at_rest,Scheme.at_rest]
    have a : Z.spatial S (initial J) i x ∈ faceSet J (initial J) i :=
      (Z.front_iff S (initial J) i _).mpr ⟨_,hx,rfl⟩
    have b : Z.spatial S (initial J) j y ∈ faceSet J (initial J) j :=
      (Z.front_iff S (initial J) j _).mpr ⟨_,hy,rfl⟩
    apply ShellScale.Local.gap (p i _ a) (p j _ b)
    rintro P hp Q hq rfl
    exact (Z.incidence S g ne hp hq).elim f r
  intro i ne x hx
  rw [Scheme.at_rest]
  exact (Z.off_dock S (initial J) ne hx).trans (neg_le_neg (ShellScale.tiny_le_one _))

theorem initial_gap :
    (build J).Gap (explicit_scale J) (ShellScale.tiny (gapBits J)) (rest J) (initial J) :=
  based_gap J (n:=60*digitsNeeded J+80) (fun _ _ h => chart J h)

#print axioms initial_gap
end PairedInteger.Strip.Topology
end
