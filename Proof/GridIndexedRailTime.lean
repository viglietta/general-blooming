import GridIndexedArithmetic

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n k m e B p : X → ℕ} {g : ∀ x, Fin (n x) → V}
  {h : ∀ x, Hub (Fin (n x))} {l r : X → V}
open TriangleTree.Balance.Zigzag
open SectionF.RegisteredListFold (nthWord_polyTime)

def railCode {m : ℕ} (n : ℕ) (v : Bool → ℕ → Fin m) (b : Bool) :=
  pack tag (List.ofFn (fun i : Fin (n+1) => v b i.val))

abbrev Rails (s : X → Word) (n : X → ℕ) (v : ∀ x, Bool → ℕ → Fin (m x)) :=
  ∀ b, Computes s (fun x => railCode (n x) (v x) b)

variable {v : ∀ x, Bool → ℕ → Fin (m x)} {j : ∀ x, Cut (n x)}

theorem rail_entry (u : Rails s n v) (b : Bool)
    (q : Tally s k) (lim : ∀ x, k x ≤ n x) :
    Tally s (fun x => (v x b (k x)).val) := by
  apply (((u b).pair q).map nthWord_polyTime).change
  intro x
  let z := fun i : Fin (n x+1) => v x b i.val
  let a : Fin (List.ofFn z).length := ⟨k x,by simp; exact lim x⟩
  have eq := FiniteDrawing.Compile.Indexed.lookup tag (List.ofFn z) a
  simpa only [railCode,a,z,tag,FiniteDrawing.Compile.Serial.addr,List.get_eq_getElem,
    List.getElem_ofFn] using eq

theorem window_time (u : Rails s n v) (a : Tally s n) (i : Tally s (fun x => (j x).val)) :
    Computes s (fun x => windowCode (Zig.window (v x) (j x))) := by
  have one := Tally.const s 1
  have lo := (i.add one).half
  have hi := a.minus i.half
  have z := i.even hi lo
  have w := i.even lo hi
  have t := i.even (lo.add one) (hi.minus one)
  have f := i.even (hi.minus one) (lo.add one)
  have fst (b : Bool) := rail_entry u b z (fun x => (Zig.limits (j x)).1)
  have snd (b : Bool) := rail_entry u b w (fun x => (Zig.limits (j x)).2.1)
  have tip (b : Bool) := rail_entry u b t (fun x => (Zig.limits (j x)).2.2.1)
  have last (b : Bool) := rail_entry u b f (by
    intro x
    have := (j x).isLt
    split <;> omega)
  have half (b : Bool) :=
    ((fst b).pair (snd b)).pair ((tip b).pair ((i.add one).when_lt (a.minus one) (last b) (tip (!b))))
  apply ((half false).pair (half true)).change
  intro x
  simp only [windowCode,Zig.window,Zig.kept,Zig.lost,Zig.following,
    TriangleTree.Balance.Zigzag.tip,TriangleTree.Balance.Zigzag.start,stop,tag,
    Bool.not_false,Bool.not_true,apply_ite Fin.val]

theorem line_time (u : Rails s n v) (a : Tally s n) :
    Computes s (fun x => pack windowCode (Zig.line (v x) (n x))) := by
  let z := fun x => n x-1
  let idx := Computes.num (n:=z)
  let src := Computes.extend s idx
  have t : Rails src (fun y => n y.1) (m:=fun y => m y.1) (fun y => v y.1) :=
    fun b => (u b).weaken idx
  have f := window_time (s:=src) (n:=fun y => n y.1) (m:=fun y => m y.1)
    (j:=fun y => y.2) (v:=fun y => v y.1) t (a.weaken idx) (Computes.inner s idx)
  exact each (f:=idx) (l:=fun x => List.finRange (z x)) (j:=fun _ => windowCode)
    (fun x => Zig.window (n:=n x) (v x)) (a.minus (Tally.const s 1)).range f

#print axioms line_time
end PairedInteger.PathList
end
