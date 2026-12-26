import IntegerTriangleFileMatrix
import PanelTime
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open PairedInteger Complexity
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.Develop
open SaddleMount.EffectivePlane (Bound)

def matrixCode (m : Matrix3) := pairWords (vcode m.1) (pairWords (vcode m.2.1) (vcode m.2.2))

theorem one_matrix {k m : ℕ} {x : V} {t : Matrix3}
    (h : Shared m x) (b : (matrixCode t).length ≤ k) :
    Shared (m+(9*k+2)) (applyM x t) := by
  simp only [matrixCode,pairWords_length] at b
  obtain ⟨d,e,r,s,u⟩ := h
  obtain ⟨a,ha,pa⟩ := start (v_height (x:=t.1) (k:=k) (by omega))
  obtain ⟨c,hc,pc⟩ := start (v_height (x:=t.2.1) (k:=k) (by omega))
  obtain ⟨f,hf,pf⟩ := start (v_height (x:=t.2.2) (k:=k) (by omega))
  let z := a*c*f
  have az : Box z (9*k) t.1 := ((pa.extend hc).extend hf).mono (by omega)
  have cz : Box z (9*k) t.2.1 := by
    unfold z
    rw [mul_comm a c]
    exact ((pc.extend ha).extend hf).mono (by omega)
  have fz : Box z (9*k) t.2.2 := by
    unfold z
    rw [mul_comm (a*c) f]
    exact (pf.extend (ha.mul hc)).mono (by omega)
  refine ⟨d*z,(e.mul ((ha.mul hc).mul hf)).mono (by omega),?_⟩
  exact ((((az.smul r).add (cz.smul s)).add ((fz.smul u).mono (by omega))).mono (by omega))

theorem matrix_limit {k m : ℕ} {x : V} {l : List Matrix3}
    (b : ∀ t ∈ l, (matrixCode t).length ≤ k) (h : Shared m x) :
    Shared (m+l.length*(9*k+2)) (l.foldl applyM x) := by
  induction l generalizing x m with
  | nil => simpa
  | cons t l ih =>
    have j := ih (fun u e => b u (List.mem_cons_of_mem _ e)) (one_matrix h (b t (by simp)))
    rw [List.length_cons,Nat.succ_mul,List.foldl_cons]
    exact j.mono (by omega)

variable {X : Type} {s : X → Word} {x : X → V} {t : X → Matrix3} {l : X → List Matrix3}

theorem multiply (hx : VecQ s x) (ht : Computes s (fun y => matrixCode (t y))) :
    VecQ s (fun y => applyM (x y) (t y)) := by
  have a : VecQ s (fun y => (t y).1) := ht.fst
  have b : VecQ s (fun y => (t y).2.1) := ht.snd.fst
  have c : VecQ s (fun y => (t y).2.2) := ht.snd.snd
  exact ((a.smul hx.x).add (b.smul hx.y)).add (c.smul hx.z)

theorem multiply_path (a : VecQ s x) (hs : Computes s (fun y => FiniteDrawing.Binary.pack matrixCode (l y))) :
    VecQ s (fun y => (l y).foldl applyM (x y)) := by
  have d := Tally.length a
  have k := Tally.length hs
  have cost := ((Tally.const s 15).mul (((Tally.const s 3).mul d).add
    (k.mul (((Tally.const s 9).mul k).add (Tally.const s 2))))).add (Tally.const s 37)
  let u := fun p : V × Matrix3 => pairWords (vcode p.1) (matrixCode p.2)
  have step := multiply (x:=Prod.fst) (t:=Prod.snd) (s:=u) (Computes.source u).fst (Computes.source u).snd
  refine fold_time (u:=applyM) (f:=vcode) (g:=matrixCode) (a:=x) (l:=l)
    step a hs cost ?_
  intro y j t eq
  obtain ⟨len,all⟩ := tail_limit matrixCode j t (k:=(FiniteDrawing.Binary.pack matrixCode (l y)).length)
    (by rw [← eq])
  have b := matrix_limit all (start (v_height (x:=x y) le_rfl))
  exact v_length (b.bound.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))

#print axioms multiply_path
end TriangleTree.Book.Jacket.Repaired.Transfer
end


