import StripSourceActual
import StripShellTime

namespace SaddleMount.Strip.Source

def D (n : ℕ) : ℚ := 12+3*(stations n:ℚ)
def radial (n : ℕ) : ℚ := 1/2^(sourceBits n)

theorem D_spec (n : ℕ) : (D n:ℝ) = boardWidth n := by simp [D,boardWidth]
theorem radial_spec (n : ℕ) : (radial n:ℝ) = sourceRadius n := by
  simp [radial,sourceRadius,tolerance]

end SaddleMount.Strip.Source

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount Strip Strip.Source
open FiniteDrawing.Compile.Serial (Computes)

variable {X : Type} {s : X → Word} {n j : X → ℕ}

theorem Tally.stations (h : Tally s n) : Tally s (fun i => Source.stations (n i)) :=
  (Tally.const s 865).add ((Tally.const s 20).mul h)

theorem Tally.sourceBits (h : Tally s n) : Tally s (fun i => Source.sourceBits (n i)) :=
  let d := (h.stations.bits).add (Tally.const s 4)
  let k := (Tally.const s 432).add ((Tally.const s 10).mul h)
  (((Tally.const s 20).add ((Tally.const s 4).mul h.stations)).add
    ((Tally.const s 18).add d)).add (((Tally.const s 10).add d).mul k)

theorem Tally.shellBits (h : Tally s n) (p : Tally s j) :
    Tally s (fun i => Source.shellBits (n i) (j i)) :=
  ((Tally.const s 40).mul h.sourceBits).add p

theorem Tally.sourceWidth (h : Tally s n) : Q s (fun i => D (n i)) :=
  (Q.const s 12).add ((Q.const s 3).mul h.stations.asRat)

theorem Tally.sourceRadius (h : Tally s n) : Q s (fun i => radial (n i)) :=
  (Q.const s 1).div h.sourceBits.binaryPower

def stripScale (n j : ℕ) := pairWords (qcode (D n)) (pairWords (qcode (radial n))
  (pairWords (Bridge.Emit.ones (shellBits n j)) (qcode (span (parameter (shellBits n j))^2))))

theorem Tally.stripScale (h : Tally s n) (p : Tally s j) :
    Computes s (fun i => PairedInteger.stripScale (n i) (j i)) :=
  h.sourceWidth.pair (h.sourceRadius.pair
    ((h.shellBits p).pair ((h.shellBits p).stripParameter.stripSpan.pow 2)))

theorem source_scale_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (I : SingleCut.Instance m) (j : ℕ),
      u (pairWords (Bridge.NCLWord.encode I) (Bridge.Emit.ones j)) = stripScale (wire I) j := by
  let inp := fun x : Word × ℕ => pairWords x.1 (Bridge.Emit.ones x.2)
  have t := Tally.length ((Computes.source inp).fst.map FreeNet.Source.Wire.writer_poly)
  have p : Tally inp Prod.snd := (Computes.source inp).snd
  obtain ⟨u,ht,e⟩ := t.stripScale p
  refine ⟨u,ht,?_⟩
  intro m I j
  simpa only [inp,FreeNet.Source.Wire.writer_spec,wire] using e (Bridge.NCLWord.encode I,j)

#print axioms source_scale_program
end PairedInteger
