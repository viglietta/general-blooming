import StripSourceSmall
import SolverShellShiftTileShape
import SolverShellShiftRecords
import SolverTriangularSerialOrdered

namespace PairedInteger
open Complexity ConvexUnfolding
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.BitGrid (Height)
open FreeNet.Distributed.Twelve.ShellScale.Code

variable {X : Type} {s : X → Word} {n : X → ℕ} {a : X → ℚ}

theorem Q.raised (v : Q s a) (p : Tally s n) : Q s (fun x => a x ^ n x) := by
  let src := fun y : ℚ × ℚ => pairWords (qcode y.1) (qcode y.2)
  have f : Q src Prod.fst := (Computes.source src).fst
  have g : Q src Prod.snd := (Computes.source src).snd
  let b := ((Tally.const s 3).mul ((Tally.length v).mul p)).add (Tally.const s 7)
  let l := fun x => List.ofFn (fun _ : Fin (n x) => a x)
  have t : Computes s (fun x => pack qcode (l x)) := by
    have y := packedRange (code:=qcode) p (fun x _ => a x) (v.weaken (Computes.num (n:=n)))
    simpa only [PathList.range_eq] using y
  have e (x) (z : List ℚ) (h : ∀ q ∈ z, q = a x) :
      z.foldl (·*·) 1 = a x ^ z.length := by
    suffices ∀ d : ℚ, z.foldl (·*·) d = d * a x ^ z.length by simpa using this 1
    induction z with
    | nil => simp
    | cons u z ih =>
      intro d
      rw [List.foldl_cons,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
        List.length_cons,h u (List.mem_cons_self ..),pow_succ']
      ring
  have entries (x) : ∀ q ∈ l x, q = a x := by simp [l]
  have h : Q s (fun x => (l x).foldl (·*·) 1) := by
    refine fold_time (f:=qcode) (g:=qcode) (u:=(·*·)) (a:=fun _ => 1) (l:=l)
      (f.mul g) (Q.const s 1) t b ?_
    intro x u w h
    have d : u.length ≤ n x := by
      have := congrArg List.length h
      simp only [l,List.length_ofFn,List.length_append] at this
      omega
    rw [e x u (fun q hq => entries x _ (by rw [h]; exact List.mem_append_left _ hq))]
    have w := (q_height (x:=a x) le_rfl).pow u.length
    rw [←Rat.cast_pow] at w
    exact q_length (w.mono (Nat.mul_le_mul_left _ d))
  apply h.change
  intro x
  dsimp only
  rw [e x _ (entries x),show (l x).length = n x by simp [l]]

noncomputable section
namespace Strip
open scoped Classical

def Exact (s : X → Word) (f : X → ℝ) := ∃ q : X → ℚ, Q s q ∧ ∀ x, (q x:ℝ) = f x
variable {f g : X → ℝ} {Y : Type} {u : Y → Word}

namespace Exact
theorem ofQ (h : Q s a) : Exact s (fun x => (a x:ℝ)) := ⟨_,h,fun _ => rfl⟩
theorem change (h : Exact s f) (e : ∀ x, f x = g x) : Exact s g := funext e ▸ h
theorem lift (h : Exact s f) (l : Y → X) (b : Computes u (fun y => s (l y))) :
    Exact u (fun y => f (l y)) := by
  obtain ⟨a,p,w⟩ := h
  exact ⟨_,p.lift l b,fun y => w (l y)⟩
theorem natural (h : Tally s n) : Exact s (fun x => (n x:ℝ)) :=
  (ofQ h.asRat).change (fun _ => by simp)
theorem digit (s : X → Word) (m : ℕ) : Exact s (fun _ => (m:ℝ)) :=
  natural (Tally.const s m)
theorem one (s : X → Word) : Exact s (fun _ => 1) := (digit s 1).change fun _ => by simp
theorem zero (s : X → Word) : Exact s (fun _ => 0) := (digit s 0).change fun _ => by simp
theorem numeral (s : X → Word) (m : ℕ) [m.AtLeastTwo] : Exact s (fun _ => OfNat.ofNat m) :=
  (digit s m).change fun _ => by norm_cast
theorem neg (h : Exact s f) : Exact s (fun x => -f x) := by
  obtain ⟨a,p,w⟩ := h
  exact (ofQ p.neg).change fun x => by simp [w]
theorem add (h : Exact s f) (v : Exact s g) : Exact s (fun x => f x+g x) := by
  obtain ⟨a,p,w⟩ := h
  obtain ⟨b,q,t⟩ := v
  exact (ofQ (p.add q)).change fun x => by simp [w,t]
theorem sub (h : Exact s f) (v : Exact s g) : Exact s (fun x => f x-g x) :=
  (h.add v.neg).change fun _ => (sub_eq_add_neg _ _).symm
theorem mul (h : Exact s f) (v : Exact s g) : Exact s (fun x => f x*g x) := by
  obtain ⟨a,p,w⟩ := h
  obtain ⟨b,q,t⟩ := v
  exact (ofQ (p.mul q)).change fun x => by simp [w,t]
theorem div (h : Exact s f) (v : Exact s g) : Exact s (fun x => f x/g x) := by
  obtain ⟨a,p,w⟩ := h
  obtain ⟨b,q,t⟩ := v
  exact (ofQ (p.div q)).change fun x => by simp [w,t]
theorem raised (h : Exact s f) (v : Tally s n) : Exact s (fun x => f x ^ n x) := by
  obtain ⟨a,p,w⟩ := h
  exact (ofQ (p.raised v)).change fun x => by simp [w]
theorem pow (h : Exact s f) (m : ℕ) : Exact s (fun x => f x^m) := h.raised (Tally.const s m)
theorem branch {P : X → Prop} [DecidablePred P] (b : Flag s P) (h : Exact s f) (v : Exact s g) :
    Exact s (fun x => if P x then f x else g x) := by
  obtain ⟨a,p,w⟩ := h
  obtain ⟨z,q,t⟩ := v
  apply (ofQ (Q.ite b.run p q)).change
  intro x
  split <;> simp [w,t]

variable {A : X → Type} [∀ x, Fintype (A x)] [∀ x, Serial.Layout (A x)]
  [∀ x, FreeNet.SerialTag (A x)]
theorem total (ls : Serial.Listed s A) (F : ∀ x, A x → ℝ)
    (h : Exact (Computes.extend s (Serial.labels A)) (fun y => F y.1 y.2)) :
    Exact s (fun x => ∑ a, F x a) := by
  obtain ⟨a,p,w⟩ := h
  let l := fun x => (Serial.list (A x)).map (fun j => a ⟨x,j⟩)
  have r : Computes s (fun x => pack qcode (l x)) := by
    apply (encodeMap (c:=Serial.labels A) (fun x j => qcode (a ⟨x,j⟩)) ls.words p).change
    intro x
    simp [pack,l,Function.comp_def]
  apply (ofQ (Q.sum_list r)).change
  intro x
  have e : (Serial.list (A x)).toFinset = Finset.univ := by ext; simp [Serial.total]
  rw [← List.sum_eq_foldl]
  simp only [l,Rat.cast_list_sum,List.map_map,Function.comp_def,w]
  rw [←List.sum_toFinset _ (Serial.nodup (A x)),e]

#print axioms total
end Exact
end Strip
end
end PairedInteger
