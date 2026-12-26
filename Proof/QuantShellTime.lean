import QuantAssemblyTime
import SnapInteger

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Quant
open TriangleTree.Deform
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

def rounded (vs : List V) (k H : ℕ) (w : Plan vs.length) :=
  w.output (gridEntry (k+1) vs) (gridInput (k+1) vs).length (Grid.costs (k+1) vs.length) H

def rationalInput (vs : List V) (k H : ℕ) (w : Plan vs.length) :=
  pairWords (pack vcode vs) (pairWords (ones k) (pairWords (ones H) w.code))

theorem grid_assembly {X : Type} {s : X → Word} {vs : X → List V} {k H N : X → ℕ}
    {w : ∀ x, Plan (vs x).length}
    (t : Computes s (fun x => pack vcode (vs x))) (u : Tally s k) (m : Tally s H)
    (r : Computes s (fun x => (w x).code)) (z : Tally s N) (bound : ∀ x, (w x).Limit (N x)) :
    Computes s (fun x => rounded (vs x) (k x) (H x) (w x)) := by
  have e := u.add (Tally.const s 1)
  have b : Tally s (fun x => (gridInput (k x+1) (vs x)).length) := Tally.length (e.pair t)
  have p : Tally s (fun x => Grid.costs (k x+1) (vs x).length) :=
    (((Tally.const s 6).mul (packedLength t).bits).add (Tally.const s 1)).add e
  have g : Table s (n:=fun x => (vs x).length) (fun x => gridEntry (k x+1) (vs x)) := by
    apply (grid_time t e).change
    intro x
    rw [gridList,range_eq]
  exact assembly (w:=w) g b p m r z bound

theorem rational_program (d : ℕ) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (vs : List V) (k H : ℕ) (w : Plan vs.length),
      w.Limit (((rationalInput vs k H w).length+2)^d) →
        u (rationalInput vs k H w) = rounded vs k H w := by
  let Jobs := Σ vs : List V, ℕ × ℕ × Plan vs.length
  let input := fun x : Jobs => rationalInput x.1 x.2.1 x.2.2.1 x.2.2.2
  let X := {x : Jobs // x.2.2.2.Limit (((input x).length+2)^d)}
  let src := fun x : X => input x.val
  have h := Computes.source src
  have pts : Computes src (fun x => pack vcode x.val.1) := h.fst
  have k : Tally src (fun x => x.val.2.1) := h.snd.fst
  have t : Tally src (fun x => x.val.2.2.1) := h.snd.snd.fst
  have n := ((Tally.length h).add (Tally.const src 2)).power d
  obtain ⟨v,p,g⟩ := grid_assembly (s:=src) (vs:=fun x => x.val.1)
    (w:=fun x => x.val.2.2.2) pts k t h.snd.snd.snd n (fun x => x.property)
  exact ⟨v,p,fun vs k H w e => g ⟨⟨vs,k,H,w⟩,e⟩⟩

def Plan.Well {m : ℕ} (w : Plan m) (f : Fin m → R) (H : ℕ) :=
  Four.distinct (w.a,w.b,w.c,w.d) ∧ Branch f H w.a w.b w.c w.d w.t ∧
  Branch f H w.a w.b w.c w.d w.u ∧ ([w.a,w.b,w.c,w.d] ++ w.t.keys ++ w.u.keys).Nodup

theorem rational_shell (d : ℕ) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (vs : List V) (k H : ℕ) (w : Plan vs.length),
      w.Well (lift ∘ vs.get) H → 2^H ≤ ((rationalInput vs k H w).length+2)^d →
      ∃ (q : Fin vs.length → V) (ts : List (Triangle (Fin vs.length))),
        u (rationalInput vs k H w) =
          pairWords (pack vcode (List.ofFn q)) (pack triangleCode ts) ∧
        (∀ j ∈ ts, j.Valid q) ∧ (∀ i, dist (lift (q i)) (lift (vs.get i)) < EffectivePlane.step k) ∧
        (∀ z : ℝ, 0 < z → General (fun i => z • lift (q i))) ∧ FileFor ts q := by
  obtain ⟨u,t,h⟩ := rational_program d
  refine ⟨u,t,?_⟩
  intro vs k H w spec len
  obtain ⟨hd,l,r,n⟩ := spec
  have a := h vs k H w (w.short (lift ∘ vs.get) l.2.2.2.2.2 r.2.2.2.2.2 len)
  have eq := grid_output (k+1) vs
  obtain ⟨ok,near,_,_,scale⟩ := snap_shell eq (by unfold Grid.costs Grid.tier; omega) hd l r n
  exact ⟨_,_,a,ok,near,scale,file_for ok scale⟩

#print axioms rational_program
#print axioms rational_shell
end PairedInteger.PathList
end
