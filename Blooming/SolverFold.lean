import SolverRegister
import SolverShort

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Register

variable {X : Type} {s : X → Word} {i n : X → ℕ}

theorem Short.field (a : Short s i) (b : Space s (fun x => Emit.ones (n x))) :
    Space s (fun x => counter (n x) (i x)) := by
  obtain ⟨w,h,e⟩ := a
  exact (Succinct.resize_space b h).change (fun x => by rw [← e]; rfl)

theorem short_width {w : X → Word} (a : Space s w) :
    Space s (fun x => Emit.ones (width w x)) := by
  apply (a.map (repeat_poly true (cat_poly polyTime_id (const_poly [true,true])))).change
  intro x
  simp [Emit.ones,width]

def ShortStep (s : X → Word) (f : X → ℕ → ℕ → ℕ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j k : Y → ℕ},
    Space u (fun y => s (x y)) → Short u j → Short u k →
      Short u (fun y => f (x y) (j y) (k y))

theorem ShortStep.advance {f : X → ℕ → ℕ → ℕ} (fast : ShortStep s f) :
    Space (code s) (fun z => code s (step f z)) := by
  have ctx : Space (code s) (fun z => s z.1) :=
    (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
  have both : Space (code s) (fun z => pairWords z.2.1 z.2.2) :=
    (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
  have a : Space (code s) (fun z => z.2.1) :=
    (both.map firstWord_polyTime).change fun _ => firstWord_pair _ _
  have b : Space (code s) (fun z => z.2.2) :=
    (both.map secondWord_polyTime).change fun _ => secondWord_pair _ _
  have sn := (Short.ofWord a).succ
  have r := fast Prod.fst ctx (Short.ofWord a) (Short.ofWord b)
  have la : Space (code s) (fun z => Emit.ones z.2.1.length) :=
    a.map (repeat_poly true polyTime_id)
  have lb : Space (code s) (fun z => Emit.ones z.2.2.length) :=
    b.map (repeat_poly true polyTime_id)
  exact ctx.pair ((sn.field la).pair (r.field lb))

theorem Short.fold (hn : Short s n) {v : X → ℕ → ℕ} (f : X → ℕ → ℕ → ℕ)
    (start : Short s (fun x => v x 0)) (fast : ShortStep s f)
    (go : ∀ x k, v x (k+1) = f x k (v x k)) (size : ∀ x k, k ≤ n x → v x k ≤ n x+2) :
    Short s (fun x => v x (n x)) := by
  obtain ⟨w,h,e⟩ := hn
  have len := short_width h
  have init : Space s (fun x => code s (atTime w v x 0)) :=
    (Space.id s).pair (((Short.const s 0).field len).pair (start.field len))
  refine ⟨_,Register.loop s f w v n h e init fast.advance go size,fun x => ?_⟩
  exact counter_value ((size x _ le_rfl).trans_lt (capacity w n e x))

#print axioms Short.fold
end Bridge.Workspace
