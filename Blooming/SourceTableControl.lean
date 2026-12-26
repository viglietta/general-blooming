import SourceTableBound

namespace FreeNet.Source.Table
open Complexity ConvexUnfolding Bridge Bridge.GateInit Bridge.SourceSpace
open SectionE.RegisteredPairMaps
open Bridge.Emit (after after_poly tail_poly head_poly)
open Wire (writer writer_poly)

def state (w i s : Word) := false :: pairWords w (pairWords i s)
def pickup (i : Word) := after ((pred i).take i.tail.length)
def qualifies (w y : Word) := clean y && decide (writer y = w)

def enter (w i : Word) :=
  if zero i then [true,false] else
    if qualifies w (pickup i) then state w (pred i) (boot (pickup i))
    else state w (pred i) []

def resume (w i s : Word) :=
  if (cycle s).headD false then
    if (cycle s).tail.headD false then [true,true] else state w i []
  else state w i (cycle s)

def step (p : Word) :=
  let w := firstWord p.tail
  let i := firstWord (secondWord p.tail)
  let s := secondWord (secondWord p.tail)
  if decide (s = []) then enter w i else resume w i s

def setup (w : Word) := state w (SourceSpace.top (pad w)) []

variable {f g h : Word → Word}

theorem state_poly (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (fun w => state (f w) (g w) (h w)) :=
  cat_poly (const_poly [false]) (pair_poly hf (pair_poly hg hh))

theorem pickup_poly (hf : PolyTime f) : PolyTime (fun w => pickup (f w)) :=
  polyTime_comp (g:=after) after_poly (take_poly (pred_poly hf) (tail_poly hf))

theorem qualifies_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [qualifies (f w) (g w)]) :=
  both (clean_poly hg) (eq_poly (polyTime_comp writer_poly hg) hf)

theorem enter_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => enter (f w) (g w)) :=
  branch (eq_poly hg (repeat_poly false hg)) (const_poly [true,false])
    (branch (qualifies_poly hf (pickup_poly hg))
      (state_poly hf (pred_poly hg) (polyTime_comp boot_poly (pickup_poly hg)))
      (state_poly hf (pred_poly hg) (const_poly [])))

theorem resume_poly (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (fun w => resume (f w) (g w) (h w)) := by
  have c := polyTime_comp cycle_poly hh
  exact cond_poly c (cond_poly (tail_poly c) (const_poly [true,true])
    (state_poly hf hg (const_poly []))) (state_poly hf hg c)

theorem step_poly : PolyTime step := by
  have t := tail_poly polyTime_id
  have w := fp t
  have i := fp (sp t)
  have s := sp (sp t)
  exact branch (eq_poly s (const_poly [])) (enter_poly w i) (resume_poly w i s)

theorem setup_poly : PolyTime setup :=
  state_poly polyTime_id (top_poly pad_poly) (const_poly [])

theorem idle (w i : Word) : step (state w i []) = enter w i := by
  simp [state,step]

theorem running (w i s : Word) : step (state w i (false::s)) = resume w i (false::s) := by
  simp [state,step]

end FreeNet.Source.Table
