import SolverBookAddressSwap

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open Comparisons Comparisons.Wing FanSample
open Growth
open Output (Tag Fans RowFan ColFan RowPages ColPages Body Boundary Supports Pages)
open SaddleKin (Side)
open Clear.Order.Layout (Tile Tags spine encode decode extra)
open Balance.Zigzag (Cut)
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

instance unitLayout : Layout Unit :=
  ⟨[()],fun _ => [],by simp,by simp⟩

instance unitTag : FreeNet.SerialTag Unit :=
  ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

theorem unit_list (s : X → Word) : Listed s (fun _ => Unit) :=
  ⟨Computes.const _ _,Count.const _ 0⟩

include h ord

theorem outer_list :
    Listed s (fun x => Cover.Outer (I x)) := by
  have a := (Serial.board h).1
  have b := (Serial.board h).2.1
  have l := (Listed.fin a.card).sum ((unit_list s).sum (Listed.bool s))
  have r := (Listed.fin b.card).sum (Listed.bool s)
  exact (((Output.rows h ord).sum (Output.cols h ord)).sum (a.sum b)).sum (l.sum r)

theorem skin_list :
    Listed s (fun x => Cover.Skin (I x)) := by
  have a := Output.all h ord (Output.borders h)
  have c := (a.sum (Listed.fin (Count.const s 2))).sum a
  exact c.sum ((outer_list h ord).sigma (B:=fun _ _ => Fin 2)
    (Listed.fin (Count.const _ 2)))

def branchCode {k : ℕ} (J : SingleCut.Instance k) (j : Cover.Outer J) :=
  code (Rim.port (Cover.select J j))

omit h ord in
theorem tip :
    Read (A:=fun x => Fans (I x)) s (fun x j => branchCode (I x) (.inl (.inl j))) := by
  refine either (s:=s) (A:=fun x => RowFan (I x)) (B:=fun x => ColFan (I x)) _ ?_ ?_
  · exact addTag (D:=fun x => RowFan (I x)) [true,false,false,false]
  exact addTag (D:=fun x => ColFan (I x)) [false,false,false,false,true]

theorem last_tip :
    Read (A:=fun x => A (I x) ⊕ B (I x)) s
      (fun x j => branchCode (I x) (.inl (.inr j))) := by
  refine either (s:=s) (A:=fun x => A (I x)) (B:=fun x => B (I x)) _ ?_ ?_
  · let c := labels (fun x => A (I x))
    have k := Computes.inner s c
    have m := rowPlaces (h.weaken c) (fun y => ord y.1) (i:=fun y => y.2) k
    have l := Count.sub (Count.mul (Count.const _ 2) m.card) (Count.const _ 1)
    exact (Computes.const _ [true,false,false,false]).cat (k.pair l)
  let c := labels (fun x => B (I x))
  have k := Computes.inner s c
  have m := colPlaces (h.weaken c) (fun y => ord y.1) (j:=fun y => y.2) k
  have l := Count.sub (Count.mul (Count.const _ 2) m.card) (Count.const _ 1)
  exact (Computes.const _ [false,false,false,false,true]).cat (k.pair l)

theorem fan_port :
    Read (A:=fun x => Fans (I x) ⊕ (A (I x) ⊕ B (I x))) s
      (fun x j => branchCode (I x) (.inl j)) :=
  either (A:=fun x => Fans (I x)) (B:=fun x => A (I x) ⊕ B (I x)) (s:=s)
    (fun x j => branchCode (I x) (.inl j)) (tip (I:=I)) (last_tip h ord)

#print axioms skin_list
#print axioms fan_port
end TriangleTree.Book.Development.Address
