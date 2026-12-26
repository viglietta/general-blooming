import SolverProductPair

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length pairWords_ne_nil
  dropWord dropWord_polyTime dropWord_spec)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
namespace Balanced

open SectionI.Reg (rangeW rangeW_polyTime)

variable {A : Type} {m : A → A → A} {c : A → Word}

def Local (c : A → Word) (m : A → A → A) : Prop :=
  Computes (fun x : A × A => pairWords (c x.1) (c x.2)) (fun x => c (m x.1 x.2))

theorem Local.round (p : Local c m) :
    Computes (pack c) (fun l => pack c (pairs m l)) := by
  obtain ⟨u,h,e⟩ := p
  have range : Computes (pack c)
      (fun l => encodeList ((List.range l.length).map ones)) := by
    apply ((Computes.source (pack c)).map (rangeW_polyTime.comp size_poly)).change
    intro l
    simp only [pack,Function.comp_apply,size_spec,List.length_map,range_spec]
  have i := Count.index (pack c)
  have data := Computes.outer (A:=fun _ => ℕ) (pack c) (fun _ => ones)
  have suffix : Computes (Scalar.indexed (pack c))
      (fun y => pack c (y.1.drop (y.2+y.2))) := by
    apply ((data.pair (Count.add i i)).map dropWord_polyTime).change
    intro y
    simp only [pack,dropWord_spec,ones_length,List.map_drop]
  have each := suffix.map (emit_poly u h)
  refine (Computes.many (c:=fun _ => ones) (l:=fun l => List.range l.length)
    (fun l i => emit u (pack c (l.drop (i+i)))) range each).change ?_
  exact fun l => scan m c u (fun a b => e (a,b)) _ _ le_rfl

#print axioms Local.round
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
