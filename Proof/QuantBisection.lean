import QuantEdge
import LengthBridge
import GridTimeList

namespace PairedInteger
open Complexity (Word pairWords pairWords_length)
open SaddleMount ExplicitNormal EffectivePlane
open FreeNet.BitGrid (Height)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

namespace Bisect

def mid (s : ℚ × ℚ) := s.1 + s.2 / 2
def advance (s : ℚ × ℚ) (q : ℚ) : ℚ × ℚ :=
  (if mid s ^ 2 ≤ q then mid s else s.1,s.2/2)

def run (q : ℚ) (k : ℕ) := (List.replicate k q).foldl advance (0,1)

def root (q : ℚ) (k : ℕ) := (run q k).1

theorem succ (q : ℚ) (k : ℕ) : run q (k+1) = advance (run q k) q := by
  rw [run,List.replicate_add,List.foldl_append]
  rfl

theorem lattice (q : ℚ) (k : ℕ) :
    (run q k).2 = 1/2^k ∧
    ∃ t : ℕ, t < 2^k ∧ (run q k).1 = (t:ℚ)/2^k := by
  induction k with
  | zero => exact ⟨by norm_num [run],0,by norm_num,by norm_num [run]⟩
  | succ k h =>
    obtain ⟨e,t,b,f⟩ := h
    rw [succ,advance]
    simp only [mid,e,f]
    constructor
    · rw [pow_succ]
      field_simp
    split
    · refine ⟨2*t+1,by rw [pow_succ]; omega,?_⟩
      push_cast
      rw [pow_succ]
      field_simp
    · refine ⟨2*t,by rw [pow_succ]; omega,?_⟩
      push_cast
      rw [pow_succ]
      field_simp

theorem height_div {t k : ℕ} (h : t ≤ 2^k) :
    Height k (((t:ℚ)/2^k : ℚ):ℝ) := by
  refine ⟨t,2^k,by positivity,?_,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  · rw [abs_of_nonneg (by positivity)]
  · push_cast
    field_simp

theorem small (q : ℚ) (k : ℕ) :
    Height k ((run q k).1:ℝ) ∧ Height k ((run q k).2:ℝ) := by
  obtain ⟨h,t,b,e⟩ := lattice q k
  rw [e,h]
  exact ⟨height_div b.le,by simpa using height_div (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=k))⟩

theorem root_small (q : ℚ) (k : ℕ) : Height k (root q k:ℝ) := (small q k).1

theorem root_nonneg (q : ℚ) (k : ℕ) : 0 ≤ (root q k:ℝ) := by
  obtain ⟨_,i,_,e⟩ := lattice q k
  rw [root,e]
  positivity

theorem bounds {x : ℝ} {q : ℚ} (h : 0 ≤ x) (u : x ≤ 1) (eq : x^2 = (q:ℝ)) (k : ℕ) :
    (root q k:ℝ) ≤ x ∧ x ≤ (root q k:ℝ) + step k := by
  induction k with
  | zero => simpa [root,run,step] using And.intro h u
  | succ k ih =>
    have mid_eq : (mid (run q k):ℝ) = (root q k:ℝ) + step k/2 := by
      rw [mid,(lattice q k).1]
      simp [root,step]
    have half : step (k+1) = step k/2 := by rw [step,step,pow_succ]; field_simp
    have p : 0 ≤ (mid (run q k):ℝ) := by
      rw [mid_eq]
      exact add_nonneg (root_nonneg _ _) (half_pos (step_pos _)).le
    rw [root,succ,advance,half]
    split
    · rename_i l
      have t : (mid (run q k):ℝ)^2 ≤ (q:ℝ) := by exact_mod_cast l
      rw [← eq,sq_le_sq,abs_of_nonneg p,abs_of_nonneg h] at t
      change (mid (run q k):ℝ) ≤ x ∧ x ≤ (mid (run q k):ℝ)+step k/2
      exact ⟨t,by rw [mid_eq]; linarith only [ih.2]⟩
    · rename_i l
      have t : (q:ℝ) ≤ (mid (run q k):ℝ)^2 := by exact_mod_cast (le_of_not_ge l)
      rw [← eq,sq_le_sq,abs_of_nonneg p,abs_of_nonneg h,mid_eq] at t
      exact ⟨ih.1,t⟩

theorem error {x : ℝ} {q : ℚ} (h : 0 ≤ x) (u : x ≤ 1) (eq : x^2 = (q:ℝ)) (k : ℕ) :
    ((root q k:ℝ)-x)^2 ≤ step k^2 := by
  obtain ⟨a,b⟩ := bounds h u eq k
  rw [sub_sq_comm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr a) (by linarith only [b]) _

def code (s : ℚ × ℚ) := pairWords (qcode s.1) (qcode s.2)

theorem advance_time :
    Computes (fun p : (ℚ × ℚ) × ℚ => pairWords (code p.1) (qcode p.2))
      (fun p => code (advance p.1 p.2)) := by
  let s := fun p : (ℚ × ℚ) × ℚ => pairWords (code p.1) (qcode p.2)
  have f : Q s (fun p => p.1.1) := (Computes.source s).fst.fst
  have g : Q s (fun p => p.1.2) := (Computes.source s).fst.snd
  have q : Q s (fun p => p.2) := (Computes.source s).snd
  have h := g.div (Q.const s 2)
  have a := f.add h
  exact (Q.ite ((a.pow 2).le q) a f).pair h

theorem code_length (q : ℚ) (k : ℕ) : (code (run q k)).length ≤ 9*k+22 := by
  have l := q_length (small q k).1
  have h := q_length (small q k).2
  rw [code,pairWords_length]
  omega

theorem initial_part {j t : List ℚ} {q : ℚ} {k : ℕ} (e : List.replicate k q = j ++ t) :
    j.foldl advance (0,1) = run q j.length := by
  have d : j.length ≤ k := by
    have p := congrArg List.length e
    simp only [List.length_append,List.length_replicate] at p
    omega
  have h := congrArg (List.take j.length) e
  simp only [List.take_replicate,min_eq_left d,List.take_left] at h
  rw [run,h]

end Bisect

open Bisect

theorem Q.bisect {X : Type} {s : X → Word} {q : X → ℚ} {k : X → ℕ}
    (a : Q s q) (h : Tally s k) : Q s (fun x => root (q x) (k x)) := by
  have t : Computes s (fun x => pack qcode (List.replicate (k x) (q x))) := by
    apply (packedRange (code:=qcode) h (fun x _ => q x) (a.weaken (Computes.num (n:=k)))).change
    intro x
    simp [List.map_const']
  have n := ((Tally.const s 9).mul h).add (Tally.const s 22)
  suffices r : Computes s (fun x => code (run (q x) (k x))) from r.fst
  refine fold_time (u:=advance) (f:=code) (g:=qcode) (a:=fun _ => (0,1))
    (l:=fun x => List.replicate (k x) (q x)) advance_time (Computes.const s _) t n ?_
  intro x j y e
  have p := congrArg List.length e
  simp only [List.length_append,List.length_replicate] at p
  rw [initial_part e]
  exact (code_length _ _).trans (by omega)

#print axioms Q.bisect
#print axioms Bisect.error
end PairedInteger
