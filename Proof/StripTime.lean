import RatComputeStrip
import LengthBridge
import StripHeight

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

theorem carry_zero (i : ℕ) : Carry i (0 : Plane) := by
  have z : Tiny i 0 := ⟨0,by simp,by simp⟩
  have o : Tiny i 1 := ⟨1,by simpa using one_le_pow₀ (show (1:ℤ) ≤ 2 by decide) (n:=i),by simp⟩
  exact ⟨1,one_ne_zero,by simp only [one_smul]; exact ⟨⟨z,z,z⟩,z,o⟩⟩

theorem Carry.total {i j : ℕ} {c z : Plane} (g : Carry j c) (h : Carry i z) :
    Carry (j+(2*i+5)) (move z c) := by
  by_cases e : denom z c = 0
  · have m : move z c = 0 := by
      unfold denom at e
      simp [move,plane,e]
    rw [m]
    exact carry_zero _
  exact g.step h e

theorem carry_total {k j : ℕ} (zs : List Plane) {c : Plane}
    (h : ∀ z ∈ zs, planeBound k z) (g : Carry j c) :
    Carry (j+zs.length*(8*k+5)) (chain zs c) := by
  induction zs generalizing c j with
  | nil => simpa [chain] using g
  | cons z zs ih =>
    have hh := g.total (carry (h z (List.mem_cons_self ..)))
    have r := ih (fun a t => h a (List.mem_cons_of_mem z t)) hh
    rw [chain,List.length_cons,Nat.succ_mul]
    rw [show j+(2*(4*k)+5)+zs.length*(8*k+5) = j+(zs.length*(8*k+5)+(8*k+5)) by omega] at r
    exact r

end SaddleMount.Strip

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Strip
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

def stripStep (c z : Plane) := Strip.move z c

theorem strip_step_time :
    Computes (fun y : Plane × Plane => pairWords (planeCode y.1) (planeCode y.2))
      (fun y => planeCode (stripStep y.1 y.2)) := by
  obtain ⟨u,h,r⟩ := strip_program
  exact ⟨u,h,fun y => r _ _⟩

theorem strip_fold (c : Plane) (l : List Plane) : l.foldl stripStep c = Strip.chain l c := by
  induction l generalizing c with
  | nil => rfl
  | cons z zs ih => rw [List.foldl_cons,ih]; rfl

variable {X : Type} {s : X → Word} {c : X → Plane} {l : X → List Plane}

theorem PlaneQ.chain (base : PlaneQ s c)
    (items : Computes s (fun x => pack planeCode (l x))) :
    PlaneQ s (fun x => Strip.chain (l x) (c x)) := by
  simp only [← strip_fold]
  have d := Tally.length base
  have k := Tally.length items
  have cost := ((Tally.const s 33).mul (((Tally.const s 4).mul d).add
    (k.mul (((Tally.const s 8).mul k).add (Tally.const s 5))))).add (Tally.const s 82)
  refine fold_time (u:=stripStep) (f:=planeCode) (g:=planeCode) (a:=c) (l:=l)
    strip_step_time base items cost ?_
  intro x j t eq
  obtain ⟨len,all⟩ := tail_limit planeCode j t (k:=(pack planeCode (l x)).length)
    (by rw [← eq])
  have b := Strip.carry_total j (fun z hz => plane_height (all z hz))
    (Strip.carry (plane_height (x:=c x) le_rfl))
  rw [strip_fold]
  exact plane_length (b.height.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))

theorem strip_chain_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (c : Plane) (zs : List Plane),
      u (pairWords (planeCode c) (pack planeCode zs)) = planeCode (Strip.chain zs c) := by
  let input := fun y : Plane × List Plane => pairWords (planeCode y.1) (pack planeCode y.2)
  have base : PlaneQ input Prod.fst := (Computes.source input).fst
  have items : Computes input (fun y => pack planeCode y.2) := (Computes.source input).snd
  obtain ⟨u,t,h⟩ := base.chain (l:=Prod.snd) items
  exact ⟨u,t,fun c zs => h (c,zs)⟩

#print axioms PlaneQ.chain
#print axioms strip_chain_program

end PairedInteger
