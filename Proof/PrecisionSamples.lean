import PrecisionAlign
import PrecisionAngle
import PrecisionForward

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.NumericInput
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity (Word)
open Bridge PairedInteger PairedInteger.Radical
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.EffectivePlane SaddleMount.ExplicitNormal
open SaddleMount.TrianglePair.Approx.Quant
open SaddleShell (Point)
open Casing (Site)
open scoped Classical
set_option maxHeartbeats 470000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}


open Numeric.FreeNet.Distributed.Twelve.ShellScale.Code (VectorData)
open Numeric.TriangleTree.SmallTest (OnSites)

def Standing {m : ℕ} (J : SingleCut.Instance m) (p : Site J → Point) :=
  ∃ L H C D K M : ℝ, L < H ∧ 0 < D ∧ 0 < M ∧ Aligned J p L H C D K M

theorem samples {p : ∀ x, Site (I x) → Point} {e : X → ℕ} {a b : X → ℚ}
    (l : Serial.Listed s (fun x => Site (I x))) (d : Tally s e)
    (h : OnSites s p) (j : ∀ x, Standing (I x) (p x))
    (u : Q s a) (v : Q s b)
    (r : ∀ i, Real.sin (angle (I i)) = (a i:ℝ) ∧ Real.cos (angle (I i)) = (b i:ℝ) ∧
      a i ^ 2 + b i ^ 2 = 1) :
    ∃ q : ∀ x, Points (I x), VecQ (Computes.extend s (Serial.labels (fun x => Site (I x))))
      (fun z => q z.1 z.2) ∧ ∀ x,
        Standing (I x) (lift ∘ q x) ∧ ∀ i, dist (lift (q x i)) (p x i) ≤ step (e x) := by
  let E := fun x => Site (I x)
  let L := Serial.labels E
  let D := d.add (Tally.const s 1)
  have t := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.fst h
  have y := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.snd h
  have z := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.thd h
  have α : Q (Computes.extend s L) (fun i => a i.1) := u.weaken L
  have β : Q (Computes.extend s L) (fun i => b i.1) := v.weaken L
  have c := z.div (Tame.rational α)
  have e' := y.sub ((Tame.rational β).mul c)
  obtain ⟨x,tx,ex⟩ := ordered l (u:=fun i j => (p i j).1) t D
  obtain ⟨g,tg,eg⟩ := c.round (D.weaken L)
  obtain ⟨k,tk,ek⟩ := e'.round (D.weaken L)
  let q := fun i j => put (a i) (b i) (x i j) (g ⟨i,j⟩) (k ⟨i,j⟩)
  refine ⟨q,VecQ.mk tx ((β.mul tg).add tk) (α.mul tg),fun i => ?_⟩
  obtain ⟨sa,cb,_⟩ := r i
  obtain ⟨_,_,_,_,_,_,l₀,y₀,w₀,g₀⟩ := j i
  refine ⟨align (I i) sa cb l₀ y₀ w₀ g₀ (x:=x i)
    (y:=fun t => g ⟨i,t⟩) (z:=fun t => k ⟨i,t⟩) (fun t => (ex i t).2)
    (fun t => (eg ⟨i,t⟩).2) (fun t => (ek ⟨i,t⟩).2),fun t => ?_⟩
  exact nearby (a:=a i) (b:=b i) (sa ▸ (sin_open (I i)).ne')
    (by rw [←sa];exact Real.abs_sin_le_one _) (by rw [←cb];exact Real.abs_cos_le_one _)
    (ex i t).1 (eg ⟨i,t⟩).1 (ek ⟨i,t⟩).1

#print axioms samples
end TriangleTree.Book.Jacket.Repaired.NumericInput
end
