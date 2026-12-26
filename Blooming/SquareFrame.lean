import ShellChart
import Mathlib.Tactic.FinCases

noncomputable section
namespace SaddleShell.Square
open Set

def L (j : Fin (3+1)) : Side :=
  match j with
  | 0 => ⟨-1,0,0,0,by norm_num⟩
  | 1 => ⟨1,0,1,0,by norm_num⟩
  | 2 => ⟨0,-1,0,0,by norm_num⟩
  | 3 => ⟨0,1,1,0,by norm_num⟩

def basis : Frame L where
  X _ := 1/2
  Y _ := 1/2
  cx := continuous_const
  cy := continuous_const
  inside i p _ := by fin_cases i <;> norm_num [L,Side.slack]
  bounded x y h := by
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    norm_num [L] at a b c d
    constructor <;> linarith

theorem exact_box : box3 = cell L := by
  ext P
  constructor
  · rintro ⟨hx,hy,hz⟩
    refine ⟨hz,fun i => ?_⟩
    fin_cases i <;> norm_num [L,Side.slack] <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · rintro ⟨hz,h⟩
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    norm_num [L,Side.slack] at a b c d
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hz⟩ <;> linarith

theorem sides (P : Point) : P ∈ lateral L ↔
    P.1 ∈ UnitRange ∧ P.2.1 ∈ UnitRange ∧ P.2.2 ∈ UnitRange ∧
    (P.1 = 0 ∨ P.1 = 1 ∨ P.2.1 = 0 ∨ P.2.1 = 1) := by
  unfold lateral
  rw [← exact_box]
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,i,hi⟩
    refine ⟨hx,hy,hz,?_⟩
    fin_cases i <;> norm_num [L,Side.slack] at hi <;> grind
  · rintro ⟨hx,hy,hz,h⟩
    refine ⟨⟨hx,hy,hz⟩,?_⟩
    rcases h with h|h|h|h
    · exact ⟨0,by norm_num [L,Side.slack,h]⟩
    · exact ⟨1,by norm_num [L,Side.slack,h]⟩
    · exact ⟨2,by norm_num [L,Side.slack,h]⟩
    · exact ⟨3,by norm_num [L,Side.slack,h]⟩

def arc (s p : ℝ) : Point :=
  if s ≤ 1 then (1,1-s,p) else if s ≤ 2 then (2-s,0,p) else (0,s-2,p)

theorem arc_inj {s t p : ℝ} (h : arc s p = arc t p) : s = t := by
  unfold arc at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> linarith

theorem arc_on {s p : ℝ} (hs : 0 ≤ s) (hv : s ≤ 3) (hp : p ∈ UnitRange) :
    arc s p ∈ lateral L := by
  rw [sides]
  unfold arc
  split_ifs <;> simp only [UnitRange,Set.mem_Icc] at hp ⊢ <;> grind

end SaddleShell.Square
