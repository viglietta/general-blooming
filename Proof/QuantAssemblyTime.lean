import QuantAssignTime
import SnapSolid
import GridComplete

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

structure Plan (m : ℕ) where
  a : Fin m
  b : Fin m
  c : Fin m
  d : Fin m
  t : Tagged (Fin m)
  u : Tagged (Fin m)

namespace Plan
variable {m : ℕ} (w : Plan m)

def paths := routes w.t w.a w.b w.c w.d ++ routes w.u w.a w.b w.c w.d

def code := pairWords
  (pairWords (pairWords (tag w.a) (tag w.b)) (pairWords (tag w.c) (tag w.d)))
  (pack addressCode w.paths)

def points (g : Fin m → V) (B p H : ℕ) :=
  jointPoints g B p H w.t w.u w.a w.b w.c w.d

def faces (g : Fin m → V) (B p H : ℕ) :=
  panels g B p H w.t w.u w.a w.b w.c w.d

def output (g : Fin m → V) (B p H : ℕ) :=
  pairWords (pack vcode (List.ofFn (w.points g B p H))) (pack triangleCode (w.faces g B p H))

def Limit (N : ℕ) := ∀ z ∈ w.paths, 2^z.path.length ≤ N

theorem short {H N : ℕ} (f : Fin m → R) (left : depth (w.t.read f) ≤ H)
    (right : depth (w.u.read f) ≤ H) (size : 2^H ≤ N) : w.Limit N := by
  intro z hz
  apply le_trans _ size
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rcases List.mem_append.mp hz with h|h
  · have := route_short f w.t _ _ _ _ z h
    omega
  · have := route_short f w.u _ _ _ _ z h
    omega

theorem update (g : Fin m → V) (B p H : ℕ) :
    let q := fixedStart g B p H w.a w.b w.c w.d
    let rows := w.paths.map (evaluate g (stableAllowance B p H) q)
    assign g (base w.a w.b w.c w.d q ++ rows.flatMap Quant.Row.points) = w.points g B p H := by
  simp only [paths,List.map_append,List.flatMap_append,route_points,←List.append_assoc]
  rfl

end Plan

variable {X : Type} {s : X → Word} {n B p H N : X → ℕ}
  {g : ∀ x, Fin (n x) → V} {w : ∀ x, Plan (n x)}

theorem assembly (t : Table s g) (u : Tally s B) (v : Tally s p) (m : Tally s H)
    (r : Computes s (fun x => (w x).code)) (z : Tally s N) (bound : ∀ x, (w x).Limit (N x)) :
    Computes s (fun x => (w x).output (g x) (B x) (p x) (H x)) := by
  let q := fun x => fixedStart (g x) (B x) (p x) (H x) (w x).a (w x).b (w x).c (w x).d
  have a := r.fst.fst.fst
  have b := r.fst.fst.snd
  have c := r.fst.snd.fst
  have d := r.fst.snd.snd
  have init : BoundaryQ s q := BoundaryQ.stable (t.point a) (t.point b) (t.point c)
    (t.point d) u v m
  let rows := fun x => (w x).paths.map
    (evaluate (g x) (stableAllowance (B x) (p x) (H x)) (q x))
  have out : Computes s (fun x => pack rowCode (rows x)) :=
    rows_time (zs:=fun x => (w x).paths) t (u.stableAllowance v m) init r.snd z bound
  have pre := initial_vertices (n:=n) init a b c d
  let ps := fun x => base (w x).a (w x).b (w x).c (w x).d (q x) ++
    (rows x).flatMap Quant.Row.points
  have points : Computes s (fun x => pack vertexCode (ps x)) :=
    append pre (all_vertices (zs:=rows) out)
  have table := table_time (ps:=ps) t points
  apply (table.pair (all_faces (zs:=rows) out)).change
  intro x
  have eq : assign (g x) (ps x) = (w x).points (g x) (B x) (p x) (H x) :=
    (w x).update (g x) (B x) (p x) (H x)
  exact congrArg (fun F => pairWords (pack vcode (List.ofFn F))
    (pack triangleCode ((rows x).flatMap Quant.Row.faces))) eq

theorem assembly_short (t : Table s g) (u : Tally s B) (v : Tally s p) (m : Tally s H)
    (r : Computes s (fun x => (w x).code)) (d : ℕ)
    (bound : ∀ x, (w x).Limit (((s x).length+2)^d)) :
    Computes s (fun x => (w x).output (g x) (B x) (p x) (H x)) :=
  assembly t u v m r (((Tally.length (Computes.source s)).add (Tally.const s 2)).power d) bound

def written {m : ℕ} (g : Fin m → V) (B p H : ℕ) (w : Plan m) :=
  pairWords (pairWords (pack vcode (List.ofFn g)) (pairWords (ones B) (ones p)))
    (pairWords (ones H) w.code)

theorem assembly_program (d : ℕ) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (g : Fin m → V) (B p H : ℕ) (w : Plan m),
      w.Limit (((written g B p H w).length+2)^d) →
        u (written g B p H w) = w.output g B p H := by
  let Jobs := Σ m : ℕ, (Fin m → V) × ℕ × ℕ × ℕ × Plan m
  let input := fun x : Jobs => written x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  let X := {x : Jobs // x.2.2.2.2.2.Limit (((input x).length+2)^d)}
  let src := fun x : X => input x.val
  have h := Computes.source src
  have grid : Table src (n:=fun x => x.val.1) (fun x => x.val.2.1) := h.fst.fst
  have b : Tally src (fun x => x.val.2.2.1) := h.fst.snd.fst
  have p : Tally src (fun x => x.val.2.2.2.1) := h.fst.snd.snd
  have t : Tally src (fun x => x.val.2.2.2.2.1) := h.snd.fst
  obtain ⟨v,k,r⟩ := assembly_short (s:=src) (n:=fun x => x.val.1)
    (w:=fun x => x.val.2.2.2.2.2) grid b p t h.snd.snd d (fun x => x.property)
  exact ⟨v,k,fun {m} g B p H w e => r ⟨⟨m,g,B,p,H,w⟩,e⟩⟩

#print axioms assembly_program
end PairedInteger.PathList
end
