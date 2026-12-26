import SolverSampleShellLatch

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Casing

variable {i j : Skin I} {x y : Cut I} {p : Outer I} {b : Bool}

theorem extra_owner (h : (.inr (p,b) : Cut I) ∈ (net I).corners i) :
    ∃ k, i = Rim.strip p k := by
  rw [Cover.actual,cut_range] at h
  rcases i with ((z|u)|z)|⟨q,u⟩
  · obtain ⟨_,_,e⟩ := h; cases e
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) u with rfl|rfl <;>
      rcases h with h|h|h <;> cases h
  · obtain ⟨_,_,e⟩ := h; cases e
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) u with rfl|rfl <;>
    rcases h with h|h|h <;> cases h <;> exact ⟨_,rfl⟩

theorem extra_strip (h : (.inr (p,b) : Cut I) ∈ (net I).corners i) :
    Bay.strip (Bay.ofFace i) = some p := by
  obtain ⟨u,rfl⟩ := extra_owner h
  exact Bay.outer_strip _

theorem mounted_layer {z : Site I} (h : (.inl z : Cut I) ∈ (net I).corners i)
    (w : Bay.strip (Bay.ofFace i) = some p) :
    z.1 = (select I p).1 := by
  rcases i with i|⟨q,j⟩
  · rw [Bay.core_strip] at w; cases w
  have e : q = p := Option.some.inj ((Bay.outer_strip q).symm.trans w)
  subst q
  rw [Cover.actual,cut_range] at h
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl|rfl <;>
    rcases h with h|h|h <;> cases h <;> rfl

theorem separate_end {z : Site I} (a : (.inl z : Cut I) ∈ (net I).corners i)
    (l : (.inr (p,b) : Cut I) ∈ (net I).corners j)
    (s : Bay.ofFace i = Bay.ofFace j) :
    sew I (.inl z) ≠ sew I (.inr (p,b)) := by
  have e := mounted_layer a ((congrArg Bay.strip s).trans (extra_strip l))
  intro h
  have t : z.1 = !(select I p).1 := congrArg Prod.fst h
  rw [e] at t
  cases u : (select I p).1 <;> simp [u] at t

theorem common_station (a : x ∈ (net I).corners i) (l : y ∈ (net I).corners j)
    (s : Bay.ofFace i = Bay.ofFace j) (g : sew I x = sew I y) : x = y := by
  rcases x with x|⟨p,b⟩ <;> rcases y with y|⟨q,c⟩
  · exact congrArg Sum.inl (show x = y from g)
  · exact (separate_end a l s g).elim
  · exact (separate_end l a s.symm g.symm).elim
  have e : p = q := Option.some.inj
    ((extra_strip a).symm.trans ((congrArg Bay.strip s).trans (extra_strip l)))
  subst q
  have z : b = c := edgeIDs_inj I p (congrArg Prod.snd g)
  rw [z]

#print axioms common_station
end Casing
end TriangleTree.Book.Jacket
