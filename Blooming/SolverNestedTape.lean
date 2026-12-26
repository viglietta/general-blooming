import SolverNestedRank
import SolverUnary

namespace Bridge.Workspace.Descent.Network
open Complexity SourceSpace ConvexUnfolding GateInit
open Emit (ones ones_length)
noncomputable section
variable {X : Type} (G : Network X)

structure Effective : Prop where
  width : Space G.code (fun x => ones (G.width x))
  source : Space G.code (fun x => (G.src x).val)
  target : Space G.code (fun x => (G.dst x).val)
  stop : Space G.code (fun x => [decide (G.rank x = 0)])
  bit : Space G.code (fun x => [if G.rank x = 0 then G.value x else false])
  call : ∀ {Y : Type} {u : Y → Word} (x : Y → X) (a b : ∀ y, Bits (G.width (x y))),
    Space u (fun y => G.code (x y)) → Space u (fun y => (a y).val) →
    Space u (fun y => (b y).val) → Space u (fun y => G.code (G.call (x y) (a y) (b y)))

def tape (w a b : Word) (d : ℕ) (u : Word) :=
  pairWords w (pairWords a (pairWords b (pairWords (ones d) u)))

def encode (q : G.Frame) := tape (G.code q.x) q.a.val q.b.val q.depth q.word

def capacity (m : ℕ) := 9*m + 4

theorem fits (q : G.Frame) : (G.encode q).length ≤ capacity (G.cap q.x) := by
  simp only [encode,tape,capacity,pairWords_length,ones_length,q.a.property,q.b.property]
  have a := G.used q.x
  have b := G.size q.x
  have c := q.depth_le
  have d := q.room
  omega

variable {G} {Y : Type} {u : Y → Word} {w a b v : Y → Word} {d : Y → ℕ}

theorem tape_space (hw : Space u w) (ha : Space u a) (hb : Space u b)
    (hd : Space u (fun y => ones (d y))) (hv : Space u v) :
    Space u (fun y => tape (w y) (a y) (b y) (d y) (v y)) :=
  hw.pair (ha.pair (hb.pair (hd.pair hv)))

theorem init_space (h : Effective G) {x : Y → X}
    (hw : Space u (fun y => G.code (x y))) :
    Space u (fun y => G.encode (G.init (x y))) :=
  tape_space hw (h.source.lift x hw) (h.target.lift x hw)
    (h.width.lift x hw) (Space.poly (const_poly []))

theorem unpack (G : Network X) :
    Space G.encode (fun q => G.code q.x) ∧
    Space G.encode (fun q => q.a.val) ∧
    Space G.encode (fun q => q.b.val) ∧
    Space G.encode (fun q => ones q.depth) ∧
    Space G.encode (fun q => q.word) := by
  have h : Space G.encode (fun q => pairWords (G.code q.x)
      (pairWords q.a.val (pairWords q.b.val (pairWords (ones q.depth) q.word)))) := Space.id _
  exact ⟨h.fstField,h.sndField.fstField,h.sndField.sndField.fstField,
    h.sndField.sndField.sndField.fstField,h.sndField.sndField.sndField.sndField⟩

theorem waiting (h : Effective G) : Space G.encode (fun q => [decide (0 < q.wait)]) := by
  obtain ⟨cx,_,_,_,word⟩ := unpack G
  have m := Short.ofUnary (h.width.lift Frame.x cx)
  exact (Short.const G.encode 0).lt_bit (m.sub (Short.wordLength word))

#print axioms fits
#print axioms waiting
end
end Bridge.Workspace.Descent.Network
