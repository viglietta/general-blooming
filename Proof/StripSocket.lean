import StripBracket

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddleMount.EffectivePlane (det)
open SaddleMount.ExplicitNormal (dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

def assemble (a : Plane) (f : ℕ → Vec) (s i : ℕ) (g : ℕ → Vec) (m : ℕ) : Bracket :=
  let j := nextId s i
  let p := f i
  let q := f j
  let x := if p = g 0 then g (m-1) else g 2
  let y := if p = g 0 then g 2 else g (m-1)
  ⟨a,p,q,f (prevId s i),f (nextId s j),x,y⟩

theorem assemble_valid {a : Plane} {f g : ℕ → Vec} {s i m : ℕ}
    (sp : 3 ≤ s) (mp : 3 ≤ m) (hi : i < s)
    (plane : ∀ j, value (f j) a = 0)
    (tilt : ∀ j k l, j < s → k < s → l < s → j ≠ k → j ≠ l → k ≠ l →
      dot (cross (f k-f j) (f l-f j)) a.1 ≠ 0)
    (attach : same (f i,f (nextId s i)) (g 0,g 1))
    (height : ∀ j, 2 ≤ j → j < m → value (g j) a < 0)
    (flat : ∀ j k l t, dot (g t-g j) (cross (g k-g j) (g l-g j)) = 0) :
    let z := assemble a f s i g m
    z.Valid ∧ ∀ j, value (g j) z.b = 0 := by
  intro z
  obtain ⟨j,l,r,ij,il,jl,ir,jr⟩ := around sp hi
  have a₁ : value z.x a < 0 := by
    simp only [z,assemble]
    split <;> apply height <;> omega
  have a₂ : value z.y a < 0 := by
    simp only [z,assemble]
    split <;> apply height <;> omega
  have a₃ : ∀ y, dot (g y-z.p) (cross (z.q-z.p) (z.x-z.p)) = 0 := by
    intro y
    simp only [z,assemble]
    split <;> simp only [same,Prod.swap_prod_mk,Prod.mk.injEq] at attach <;>
      rcases attach with ⟨e,t⟩|⟨e,t⟩ <;> rw [e,t] <;> apply flat
  have a₄ : dot (z.y-z.p) (cross (z.q-z.p) (z.x-z.p)) = 0 := by
    have v : ∃ y, z.y = g y := by
      simp only [z,assemble]; split <;> exact ⟨_,rfl⟩
    obtain ⟨y,e⟩ := v
    rw [e]
    exact a₃ y
  have v : z.Valid := ⟨plane _,plane _,plane _,plane _,a₁,a₂,
    tilt _ _ _ hi j l ij il jl,tilt _ _ _ j hi r ij.symm jr ir,a₄⟩
  exact ⟨v,fun j => v.on_blade _ (a₃ j)⟩

variable {m : ℕ} (J : SingleCut.Instance m)

def socket (b : Blade J) :=
  let t := parent J (.inr b)
  assemble (datum J) (label J t) (sideCount J t) (sides J (.inr b)).1
    (label J (.inr b)) (sideCount J (.inr b))

attribute [local irreducible] label view tileView View.atNum sideCount

theorem socket_spec (b : Blade J) :
    (socket J b).Valid ∧ ∀ j, value (label J (.inr b) j) (socket J b).b = 0 := by
  let t := parent J (.inr b)
  let s := sideCount J t
  let k := (sides J (.inr b)).1
  obtain ⟨_,hi,_,g⟩ := incidence J (.inr b) (by simp [Scheme.root])
  have z : 1 < sideCount J (.inr b) := lt_of_lt_of_le (by decide) (sizes J (.inr b)).1
  rw [blade_head] at g
  simp only [edge,zero_add,Nat.mod_eq_of_lt z,← next_mod hi] at g
  exact assemble_valid (sizes J t).1 (sizes J (.inr b)).1 hi
    (base_zero J ((build J).D.mount b))
    (fun _ _ _ => base_turn J ((build J).D.mount b)) g
    (fun _ => side_depth J b) (nominal_flat J (.inr b))

#print axioms socket_spec
end PairedInteger.Strip
end
