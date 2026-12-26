import StripTopologyBlueprint
import PolygonRootSupport

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell.DividerMotion
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {d m : ℕ} {J : SingleCut.Instance m} {i : Tile J}

def step (k : Fin d) : Fin d := if h : k.val+1 < d then ⟨_,h⟩ else ⟨0,by omega⟩
def back (k : Fin d) : Fin d := if h : k.val = 0 then ⟨d-1,by omega⟩ else ⟨k.val-1,by omega⟩

theorem step_val (k : Fin d) : (step k).val = (k.val+1)%d := by
  unfold step
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [show k.val+1=d by omega,Nat.mod_self]

theorem step_eq (k : Fin d) : (step k).val = if k.val+1 < d then k.val+1 else 0 := by
  unfold step
  split <;> rfl

theorem back_eq (k : Fin d) : (back k).val = if k.val=0 then d-1 else k.val-1 := by
  unfold back
  split <;> rfl

theorem step_back (k : Fin d) : step (back k) = k := by
  apply Fin.ext
  simp only [step_eq,back_eq]
  split_ifs <;> omega

theorem back_step (k : Fin d) : back (step k) = k := by
  apply Fin.ext
  rw [back_eq,step_eq]
  by_cases h : k.val+1 < d
  · rw [ite_eq_left h,ite_eq_right (by omega : k.val+1 ≠ 0)]
    omega
  rw [ite_eq_right h,ite_eq_left rfl]
  omega

theorem step_ne (n : 3 ≤ d) (k : Fin d) : step k ≠ k := by
  intro h
  have t := congrArg Fin.val h
  unfold step at t
  split at t <;> simp only at t <;> omega

theorem turn_ne (n : 3 ≤ d) (k : Fin d) : back k ≠ step k := by
  intro h
  have t := congrArg Fin.val h
  unfold step back at t
  split_ifs at t <;> simp only at t <;> omega

def first (rev : Bool) : Equiv.Perm (Fin d) :=
  if rev then ⟨step,back,back_step,step_back⟩ else Equiv.refl _

def last (rev : Bool) (k : Fin d) := if rev then k else step k

structure Cycle (d : ℕ) where
  count : 3 ≤ d
  p : Fin d → Point
  rev : Bool
  strict : ∀ k j, k ≠ j → step k ≠ j → 0 < turn (p (first rev k)) (p (last rev k)) (p j)

namespace Cycle
variable (C : Cycle d)

def test (k : Fin d) := turn (C.p (first C.rev k)) (C.p (last C.rev k))
def expose (k : Fin d) (x : Point) := C.test k x + C.test (back k) x

theorem origin (k : Fin d) : C.test k (C.p k) = 0 := by
  cases h : C.rev <;> simp [test,first,last,h]

theorem finish (k : Fin d) : C.test k (C.p (step k)) = 0 := by
  cases h : C.rev <;> simp [test,first,last,h]

theorem at_point (k : Fin d) : C.expose k (C.p k) = 0 := by
  have f := C.finish (back k)
  rw [step_back] at f
  rw [expose,f,C.origin,add_zero]

theorem weak (k j : Fin d) : 0 ≤ C.test k (C.p j) := by
  by_cases n : k = j
  · rw [←n,C.origin]
  by_cases z : step k = j
  · rw [←z,C.finish]
  exact (C.strict k j n z).le

theorem exposed {k j : Fin d} (e : k ≠ j) : 0 < C.expose k (C.p j) := by
  by_cases z : step k = j
  · subst j
    exact add_pos_of_nonneg_of_pos (C.weak _ _)
      (C.strict _ _ (turn_ne C.count k) (by rw [step_back]; exact e))
  exact add_pos_of_pos_of_nonneg (C.strict k j e z) (C.weak _ _)

theorem injective : Function.Injective C.p := by
  intro i j h
  by_contra e
  have u := C.exposed e
  rw [←h,C.at_point] at u
  exact lt_irrefl _ u

def hull := convexHull ℝ (Set.range C.p)
theorem mem (k : Fin d) : C.p k ∈ C.hull := subset_convexHull ℝ _ (Set.mem_range_self _)

theorem full : (interior C.hull).Nonempty := by
  let k : Fin d := ⟨0,by have := C.count; omega⟩
  have b : k ≠ back k := by
    intro e
    exact step_ne C.count k ((congrArg step e).trans (step_back k))
  exact Root.triangle_interior (convex_convexHull ℝ _) (C.mem _) (C.mem _) (C.mem _)
    (C.strict k (back k) b (turn_ne C.count k).symm)

theorem needed (k : Fin d) : C.p k ∉ convexHull ℝ (Set.range C.p \ {C.p k}) := by
  have t : convexHull ℝ (Set.range C.p \ {C.p k}) ⊆ {x | 0 < C.expose k x} := by
    apply convexHull_min
    · rintro _ ⟨⟨j,rfl⟩,h⟩
      exact C.exposed (by rintro rfl; exact h rfl)
    intro x hx y hy s t hs ht e
    change 0 < C.expose k x at hx
    change 0 < C.expose k y at hy
    change 0 < C.expose k (s • x + t • y)
    rw [show C.expose k (s • x + t • y) = s*C.expose k x + t*C.expose k y by
      simp only [expose,test,turn_mix e]
      ring]
    rcases lt_or_eq_of_le hs with a|a
    · exact add_pos_of_pos_of_nonneg (mul_pos a hx) (mul_nonneg ht hy.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs hx.le) (mul_pos (by linarith) hy)
  intro h
  exact (C.at_point k).not_gt (t h)

def outline : Outline C.hull where
  verts := Finset.univ.image C.p
  hull := by simp [hull]
  full := C.full
  needed := by
    simp only [Finset.coe_image,Finset.coe_univ,Set.image_univ,Finset.mem_image,Finset.mem_univ,
      true_and]
    rintro _ ⟨k,rfl⟩
    exact C.needed k

def vertex : Fin d ≃ C.outline.Vertex := Equiv.ofBijective
    (fun k => (⟨C.p k,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩ : C.outline.Vertex)) (by
  constructor
  · exact fun _ _ h => C.injective (congrArg Subtype.val h)
  intro x
  obtain ⟨k,_,e⟩ := Finset.mem_image.mp x.property
  exact ⟨k,Subtype.ext e⟩)

theorem consecutive (k : Fin d) :
    C.outline.next (C.vertex (first C.rev k)) = C.vertex (last C.rev k) := by
  apply C.outline.next_unique
  constructor
  · apply C.vertex.injective.ne
    cases C.rev
    · exact (step_ne C.count k).symm
    exact step_ne C.count k
  intro x u v
  obtain ⟨j,rfl⟩ := C.vertex.surjective x
  apply C.strict k j
  · cases h : C.rev
    · exact fun e => u (by rw [e,h]; rfl)
    exact fun e => v (by rw [e,h]; rfl)
  cases h : C.rev
  · exact fun e => v (by rw [←e,h]; rfl)
  exact fun e => u (by rw [←e,h]; rfl)

#print axioms consecutive
end Cycle
end PairedInteger.Strip.Topology
end
