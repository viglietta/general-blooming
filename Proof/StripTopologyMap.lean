import StripTopologyGap
import SolverShellShiftExact

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set Complexity SaddleShell
open SaddleMount.Strip.Source (wire sourceRadius sourceBits stations station_count)
open SaddleMount.EffectivePlane (lift)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.Distributed.DividerTree (Support)
open ShellScale (tiny)
open ShellScale.Local (Chart Gauge Reserved Parameters capacity)
open ShellScale.Rational (TripleCost RailBound)

def zeroPoint (J : SingleCut.Instance m) (i : Tile J) (k : ℕ) : SaddleKin.V :=
  Sum.elim (fun z => point J (.inl z) k)
    (fun y => Front.put (build J) (explicit_scale J) 0 y ((view J (.inr y)).atNum k)) i

theorem zero_eq (J : SingleCut.Instance m) (i : Tile J) (k : ℕ) :
    SaddleKin.coords (zeroPoint J i k) = (build J).spatial (explicit_scale J) 0 i
      ((view J i).atNum k) := by
  cases i <;> rfl

def zeroLabel (J : SingleCut.Instance m) (i : Tile J) (k : ℕ) := retrieve (zeroPoint J i k)

def zeroRow (J : SingleCut.Instance m) (i : Tile J) := List.ofFn (fun k : Fin 12 => zeroLabel J i k)

def zeroFile (J : SingleCut.Instance m) := pack (fun i => pack vcode (zeroRow J i)) (Serial.list (Tile J))

section
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {b : ∀ x, Blade (I x)} {j : X → ℕ} {t : ∀ x, Tile (I x)}

theorem zero_blade (a : Start s I) (w : Computes s (fun x => Serial.code (b x))) (p : Tally s j) :
    Solid s (fun x => zeroPoint (I x) (.inr (b x)) (j x)) := by
  let L := fun x => Row (I x)
  let R := fun x => Col (I x)
  apply Solid.sumCases (A:=L) (B:=R) (v:=b) w (fun x z => zeroPoint (I x) (.inr z) (j x))
  · let c := Serial.labels L
    have h := a.lift Sigma.fst (Computes.outer s c)
    have d := Computes.inner s c
    have g := h.left (l:=fun y => y.2) d
    have e := g.axis.move .left (g.atNum (p.weaken c)) (Exact.zero _)
    exact e
  let c := Serial.labels R
  have h := a.lift Sigma.fst (Computes.outer s c)
  have d := Computes.inner s c
  have g := h.right (k:=fun y => y.2) d
  exact g.axis.move .right (g.atNum (p.weaken c)) (Exact.zero _)

theorem zero_tile (a : Start s I) (w : Computes s (fun x => Serial.code (t x))) (p : Tally s j) :
    Solid s (fun x => zeroPoint (I x) (t x) (j x)) := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  apply Solid.sumCases (A:=A) (B:=B) (v:=t) w (fun x z => zeroPoint (I x) z (j x))
  · let c := Serial.labels A
    have f := (a.lift Sigma.fst (Computes.outer s c)).panel (b:=fun y => y.2)
      (Computes.inner s c) (p.weaken c)
    simpa only [zeroPoint,Sum.elim_inl] using f
  let c := Serial.labels B
  exact zero_blade (a.lift Sigma.fst (Computes.outer s c)) (b:=fun y => y.2)
    (Computes.inner s c) (p.weaken c)

theorem zero_read (a : Start s I) (w : Computes s (fun x => Serial.code (t x))) (p : Tally s j) :
    VecQ s (fun x => zeroLabel (I x) (t x) (j x)) ∧
    ∀ x, lift (zeroLabel (I x) (t x) (j x)) = SaddleKin.coords (zeroPoint (I x) (t x) (j x)) := by
  obtain ⟨q,e,b⟩ := (zero_tile a (t:=t) w p).vector
  have y (x) : zeroLabel (I x) (t x) (j x) = q x := recover _ _ (b x)
  exact ⟨e.change (fun x => congrArg vcode (y x).symm),fun x => by rw [y]; exact b x⟩

attribute [local irreducible] zeroLabel

theorem zero_row (a : Start s I) (w : Computes s (fun x => Serial.code (t x))) :
    Computes s (fun x => pack vcode (zeroRow (I x) (t x))) := by
  let f := fun _ : X => 12
  apply table (fun x => zeroLabel (I x) (t x)) (b:=f) (Tally.const s 12)
  exact (zero_read (s:=Computes.extend s (Computes.num (n:=f)))
    (I:=fun y => I y.1) (t:=fun y => t y.1) (j:=fun y => y.2.val)
    (a.lift Sigma.fst (Computes.outer s (Computes.num (n:=f))))
    (w.weaken (Computes.num (n:=f))) (Computes.inner s (Computes.num (n:=f)))).1

attribute [local irreducible] zeroRow
theorem zero_file (a : Start s I) : Computes s (fun x => zeroFile (I x)) := by
  let c := Serial.labels (fun x => Tile (I x))
  have d := a.lift Sigma.fst (Computes.outer s c)
  exact encodeMap (c:=c) (fun x i => pack vcode (zeroRow (I x) i)) (Serial.tiles a).words
    (zero_row d (t:=fun y => y.2) (Computes.inner s c))

end

variable (J)

theorem zero_spec (i : Tile J) (k : ℕ) :
    lift (zeroLabel J i k) = (build J).spatial (explicit_scale J) 0 i ((view J i).atNum k) := by
  let w : Unit → Word := fun _ => []
  have h : Start w (fun _ => J) := Computes.const _ _
  exact ((zero_read h (t:=fun _ => i) (Computes.const _ _) (Tally.const w k)).2 ()).trans (zero_eq J i k)

theorem zero_height (i : Tile J) (k : Fin 12) :
    TripleCost (zeroFile J).length (lift (zeroLabel J i k)) := by
  have a := entry_length (fun r => pack vcode (zeroRow J r)) (Serial.total i)
  have e : zeroLabel J i k ∈ zeroRow J i := List.mem_ofFn.mpr ⟨k,rfl⟩
  exact v_height (x:=zeroLabel J i k) ((entry_length vcode e).trans a)

theorem zero_vertices (i : Tile J) :
    ShellScale.Local.Vertices (zeroFile J).length ((build J).sheet (explicit_scale J) 0 i) := by
  intro v
  obtain ⟨n,e⟩ := rim_ordinal (build J) (explicit_scale J) 0 i v
  have t : tileView (build J) (explicit_scale J) 0 i = view J i := by
    rcases i with u|l|k <;> simp only [view,tileView,Scheme.rawHead,Scheme.sheet,Scheme.rowSheet,Scheme.colSheet,Sum.elim_inl,Sum.elim_inr]
  rw [t] at n
  have b := zero_height J i ⟨_,n.trans_le (sizes J i).2⟩
  rw [zero_spec] at b
  rw [Scheme.world_eq,←show (build J).spatial (explicit_scale J) 0 i
      ((tileView (build J) (explicit_scale J) 0 i).atNum _) =
      (build J).spatial (explicit_scale J) 0 i v.val from congrArg Prod.fst e,t]
  exact b

#print axioms zero_vertices
#print axioms zero_file
end PairedInteger.Strip.Topology
end
