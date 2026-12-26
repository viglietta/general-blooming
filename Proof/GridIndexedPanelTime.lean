import GridIndexedPrefix

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n k m e B p : X → ℕ} {g : ∀ x, Fin (n x) → V}
  {h : ∀ x, Hub (Fin (n x))} {l r : X → V}
open SaddleMount.TrianglePair.Wing.Zig

def panelCode {n : ℕ} (t : Panel (Fin n)) :=
  pairWords (windowCode t.window) (pairWords (boundaryCode t.before)
    (pairWords (boundaryCode t.off) (boundaryCode t.along)))

variable {b : X → Boundary} {w : ∀ x, Window (Fin (n x))}
  {ws : ∀ x, List (Window (Fin (n x)))} {i : ∀ x, Fin (ws x).length}

theorem ordinary_time (t : Table s g) (a : Tally s k) (p : BoundaryQ s b)
    (q : Computes s (fun x => windowCode (w x))) :
    Computes s (fun x => panelCode (ordinary (g x) (k x) (b x) (w x))) := by
  have u := arrow_time (w:=w) t a q
  obtain ⟨f,d,h⟩ := deliver_time
  have v : BoundaryQ s (fun x => (w x).exit (g x) (k x) (b x)) := by
    apply ((p.pair u).map d).change
    intro x
    exact h (b x,arrow (g x) (k x) (w x))
  have y := t.point (a:=fun x => (w x).a) q.fst.fst.fst
  have z := t.point (a:=fun x => (w x).b) q.fst.fst.snd
  have x := t.point (a:=fun x => (w x).x) q.fst.snd.fst
  have d := t.point (a:=fun x => (w x).d) q.snd.fst.fst
  have l := t.point (a:=fun x => (w x).f) q.snd.fst.snd
  have j := t.point (a:=fun x => (w x).y) q.snd.snd.fst
  have r := BoundaryQ.mk p.b v.a p.d v.c (y.axis z x a).free p.bd v.ac (d.axis l j a).free
  exact q.pair (p.pair (r.pair v))

theorem read_time (t : Table s g) (a : Tally s k) (p : BoundaryQ s b)
    (q : Computes s (fun x => pack windowCode (ws x)))
    (u : Tally s (fun x => (i x).val)) :
    Computes s (fun x => panelCode (Zig.read (g x) (k x) (b x) (ws x) (i x))) := by
  let root := fun x => (ws x).get ⟨0,Nat.zero_lt_of_lt (i x).isLt⟩
  let v := fun x => (ws x).get (i x)
  let l := fun x => (ws x).tail.take ((i x).val-1)
  let c := fun x => windowCode (m:=n x)
  have zero := Tally.const s 0
  have first := get_of (l:=ws) (c:=c) q (i:=fun x => ⟨0,Nat.zero_lt_of_lt (i x).isLt⟩) zero
  have curr := get_of (l:=ws) (c:=c) q (i:=i) u
  have firstv := launch_time (w:=v) t a p curr
  have init := curr.pair (p.pair (firstv.2.pair firstv.1))
  have pref := take_of (l:=fun x => (ws x).tail) (c:=c) (tail_of (l:=ws) (c:=c) q)
    (u.minus (Tally.const s 1)) (by intro x; rw [List.length_tail]; exact Nat.sub_le_sub_right (i x).isLt.le _)
  have start := (launch_time (w:=root) t a p first).1
  have z := full_fold (ws:=l) t a start pref
  have out := ordinary_time (w:=v) t a z curr
  apply ((u.asRat.eq zero.asRat).choose init out).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,Nat.cast_inj,Zig.read]
  split <;> rfl

theorem batch_time (t : Table s g) (a : Tally s k) (p : BoundaryQ s b)
    (q : Computes s (fun x => pack windowCode (ws x))) :
    Computes s (fun x => pack panelCode (batch (g x) (k x) (b x) (ws x))) := by
  let l := fun x => (ws x).length
  let idx := Computes.num (n:=l)
  let src := Computes.extend s idx
  have z := read_time (s:=src) (g:=fun y => g y.1) (n:=fun y => n y.1)
    (ws:=fun y => ws y.1) (b:=fun y => b y.1) (k:=fun y => k y.1)
    (i:=fun y => y.2) (t.weaken idx) (a.weaken idx) (p.weaken idx) (q.weaken idx)
    (Computes.inner s idx)
  have len := count_of (l:=ws) (c:=fun x => windowCode (m:=n x)) q
  apply (each (f:=idx) (l:=fun x => List.finRange (l x))
    (j:=fun x => panelCode (n:=n x)) (fun x => Zig.read (g x) (k x) (b x) (ws x)) len.range z).change
  intro x
  rw [Zig.list_eq]

variable {z : ∀ x, Panel (Fin (n x))} {zs : ∀ x, List (Panel (Fin (n x)))}

abbrev PanelQ (s : X → Word) (z : ∀ x, Panel (Fin (n x))) :=
  Computes s (fun x => panelCode (z x))

theorem PanelQ.faces (r : PanelQ s z) :
    Computes s (fun x => pack triangleCode (z x).faces) := by
  have a : BoundaryQ s (fun x => (z x).before) := r.snd.fst
  have b : BoundaryQ s (fun x => (z x).off) := r.snd.snd.fst
  have c : BoundaryQ s (fun x => (z x).along) := r.snd.snd.snd
  have u := r.fst.fst.fst.fst.pair a.a
  have v := r.fst.fst.fst.snd.pair a.b
  have x := r.fst.fst.snd.fst.pair c.a
  have d := r.fst.snd.fst.fst.pair a.c
  have f := r.fst.snd.fst.snd.pair a.d
  have y := r.fst.snd.snd.fst.pair c.c
  exact ((u.pair v).pair (x.pair b.ab)).pair (((d.pair f).pair (y.pair b.cd)).pair (Computes.const s []))

theorem PanelQ.points (r : PanelQ s z) :
    Computes s (fun x => pack vertexCode (z x).points) := by
  have a : BoundaryQ s (fun x => (z x).along) := r.snd.snd.snd
  exact (r.fst.fst.snd.fst.pair a.a).pair ((r.fst.snd.snd.fst.pair a.c).pair (Computes.const s []))

theorem panel_tables (r : Computes s (fun x => pack panelCode (zs x))) :
    Computes s (fun x => pack vertexCode ((zs x).flatMap Panel.points)) ∧
    Computes s (fun x => pack triangleCode ((zs x).flatMap Panel.faces)) := by
  let c := fun x => panelCode (n:=n x)
  have v : PanelQ (Computes.extend s c) (n:=fun i => n i.1) (fun i => i.2) := Computes.inner s c
  exact ⟨flatten (f:=c) (l:=zs) (j:=fun x => vertexCode (m:=n x)) (fun _ => Panel.points) r v.points,
    flatten (f:=c) (l:=zs) (j:=fun x => triangleCode (m:=n x)) (fun _ => Panel.faces) r v.faces⟩

#print axioms batch_time
#print axioms panel_tables
end PairedInteger.PathList
end
