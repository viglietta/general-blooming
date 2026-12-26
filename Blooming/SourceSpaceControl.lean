import SourceSpaceGraph

namespace Bridge.SourceSpace
open Complexity SingleCut ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic SectionF.SignedRationalField

def run (d a b s : Word) := false :: false :: pairWords d (pairWords a (pairWords b s))
def done (v : Bool) (s : Word) := true :: v :: s
def pending (i d a b s : Word) := pairWords i (pairWords d (pairWords a (pairWords b s)))
def more (i d a b s : Word) := false :: true :: pending i d a b s
def packet (w z : Word) := false :: pairWords w z
def top (a : Word) := List.replicate a.length false ++ [true]
def pred (x : Word) := Controller.field x.length (value x - 1)
def zero (x : Word) := decide (x = List.replicate x.length false)
def midpoint (x a : Word) := x.take a.length

def down (w q : Word) :=
  let d := firstWord q
  let a := firstWord (secondWord q)
  let b := firstWord (secondWord (secondWord q))
  let s := secondWord (secondWord (secondWord q))
  if decide (d = []) then done (decide (a = b) || edge w a b) s
  else more (top a) d.tail a b s

def loop (q : Word) :=
  let i := firstWord q
  let t := secondWord q
  let d := firstWord t
  let a := firstWord (secondWord t)
  let s := secondWord (secondWord (secondWord t))
  if zero i then done false s
  else run d a (midpoint (pred i) a) (false :: pairWords (pred i) t)

def up (q : Word) :=
  let second := q.tail.headD false
  let t := q.tail.tail
  let i := firstWord t
  let d := firstWord (secondWord t)
  let b := firstWord (secondWord (secondWord (secondWord t)))
  let s := secondWord (secondWord (secondWord (secondWord t)))
  if q.headD false then
    if second then done true s
    else run d (midpoint i b) b (true :: t)
  else false :: true :: t

def cycle (p : Word) :=
  let w := firstWord p.tail
  let z := secondWord p.tail
  if z.headD false then
    if decide (z.tail.tail = []) then [true,z.tail.headD false]
    else packet w (up z.tail)
  else packet w (if z.tail.headD false then loop z.tail.tail else down w z.tail.tail)

def boot (w : Word) :=
  let a := false :: firstWord w
  let b := true :: firstWord w
  packet w (run (ones a.length) a b [])

variable {f g a b s : Word → Word} {u : Word → Bool}

theorem run_poly (hf : PolyTime f) (ha : PolyTime a) (hb : PolyTime b) (hs : PolyTime s) :
    PolyTime (fun w => run (f w) (a w) (b w) (s w)) :=
  cat_poly (const_poly [false,false]) (pair_poly hf (pair_poly ha (pair_poly hb hs)))

theorem done_poly (hu : PolyTime (fun w => [u w])) (hs : PolyTime s) :
    PolyTime (fun w => done (u w) (s w)) :=
  cat_poly (const_poly [true]) (prepend hu hs)

theorem more_poly (hf : PolyTime f) (hg : PolyTime g)
    (ha : PolyTime a) (hb : PolyTime b) (hs : PolyTime s) :
    PolyTime (fun w => more (f w) (g w) (a w) (b w) (s w)) :=
  cat_poly (const_poly [false,true]) (pair_poly hf (pair_poly hg (pair_poly ha (pair_poly hb hs))))

theorem packet_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => packet (f w) (g w)) :=
  cat_poly (const_poly [false]) (pair_poly hf hg)

theorem top_poly (hf : PolyTime f) : PolyTime (fun w => top (f w)) :=
  cat_poly (repeat_poly false hf) (const_poly [true])

theorem pred_poly (hf : PolyTime f) : PolyTime (fun w => pred (f w)) := by
  refine polyTime_congr (fun w => ?_) (field_poly hf
    (differenceOf_polyTime _ _ hf (const_poly [true])))
  rw [differenceOf_spec,subtract_value]
  rfl

theorem down_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => down (f w) (g w)) := by
  have d := fp hg
  have a := fp (sp hg)
  have b := fp (sp (sp hg))
  have s := sp (sp (sp hg))
  exact branch (eq_poly d (const_poly []))
    (done_poly (either (eq_poly a b) (edge_poly hf a b)) s)
    (more_poly (top_poly a) (tail_poly d) a b s)

theorem loop_poly (hf : PolyTime f) : PolyTime (fun w => loop (f w)) := by
  have a := fp (sp (sp hf))
  have i := fp hf
  exact branch (eq_poly i (repeat_poly false i))
    (done_poly (const_poly [false]) (sp (sp (sp (sp hf)))))
    (run_poly (fp (sp hf)) a (take_poly (pred_poly i) a)
      (cat_poly (const_poly [false]) (pair_poly (pred_poly i) (sp hf))))

theorem up_poly (hf : PolyTime f) : PolyTime (fun w => up (f w)) := by
  have t := tail_poly (tail_poly hf)
  have b := fp (sp (sp (sp t)))
  exact cond_poly hf (cond_poly (tail_poly hf)
    (done_poly (const_poly [true]) (sp (sp (sp (sp t)))))
    (run_poly (fp (sp t)) (take_poly (fp t) b) b (cat_poly (const_poly [true]) t)))
    (cat_poly (const_poly [false,true]) t)

theorem cycle_poly : PolyTime cycle := by
  have w := fp (tail_poly polyTime_id)
  have z := sp (tail_poly polyTime_id)
  have t := tail_poly z
  have u := tail_poly t
  exact cond_poly z (branch (eq_poly u (const_poly []))
    (cat_poly (const_poly [true]) (head_poly t)) (packet_poly w (up_poly t)))
    (packet_poly w (cond_poly t (loop_poly u) (down_poly w u)))

theorem boot_poly : PolyTime boot := by
  have a := cat_poly (const_poly [false]) firstWord_polyTime
  exact packet_poly polyTime_id (run_poly (repeat_poly true a) a
    (cat_poly (const_poly [true]) firstWord_polyTime) (const_poly []))

end Bridge.SourceSpace
