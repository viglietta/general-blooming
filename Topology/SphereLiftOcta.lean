import DiskOcta
import SphereLiftPatch

noncomputable section
namespace SurfaceExact.BitCover
open SurfaceExact.Disk

def radialHomeo : Sphere ≃ₜ octa :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective normalize normalize_bij)
    normalize_cont

private def sign (s : Bool) (x : ℝ) : ℝ := if s then x else -x

private theorem abs_sign (s : Bool) (x : ℝ) : |sign s x| = |x| := by
  cases s <;> simp [sign]

private def equator (s : Bool) (t : DiskI) : octa :=
  ⟨(coord t,sign s (1-|coord t|),0),by
    have h : |coord t| ≤ 1 := by
      unfold coord
      exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
    change |coord t| + |sign s (1-|coord t|)| + |(0:ℝ)| = 1
    rw [abs_sign,abs_of_nonneg (sub_nonneg.mpr h),abs_zero]
    ring⟩

private theorem equator_cont (s : Bool) : Continuous (equator s) := by
  unfold equator coord sign
  cases s <;> simp <;> fun_prop

private theorem equator_conn : IsPreconnected {p : octa | p.val.2.2 = 0} := by
  have meet : equator true 0 = equator false 0 := by
    apply Subtype.ext
    norm_num [equator,sign,coord]
  suffices eq : {p : octa | p.val.2.2 = 0} =
      Set.range (equator true) ∪ Set.range (equator false) by
    rw [eq]
    exact IsPreconnected.union _ ⟨0,rfl⟩ ⟨0,meet.symm⟩
      (isPreconnected_range (equator_cont true)) (isPreconnected_range (equator_cont false))
  ext p
  constructor
  · intro hz
    change p.val.2.2 = 0 at hz
    have hs : |p.val.1| + |p.val.2.1| + |p.val.2.2| = 1 := p.property
    rw [hz,abs_zero,add_zero] at hs
    obtain ⟨lo,hi⟩ := abs_le.mp (show |p.val.1| ≤ 1 by linarith [abs_nonneg p.val.2.1])
    let t : DiskI := ⟨(p.val.1+1)/2,by constructor <;> linarith⟩
    have ht : coord t = p.val.1 := by unfold coord t; dsimp; ring
    rcases le_total 0 p.val.2.1 with hy|hy
    · refine Or.inl ⟨t,Subtype.ext (Prod.ext ht (Prod.ext ?_ hz.symm))⟩
      change 1-|coord t| = p.val.2.1
      rw [ht]
      rw [abs_of_nonneg hy] at hs
      linarith
    · refine Or.inr ⟨t,Subtype.ext (Prod.ext ht (Prod.ext ?_ hz.symm))⟩
      change -(1-|coord t|) = p.val.2.1
      rw [ht]
      rw [abs_of_nonpos hy] at hs
      linarith
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩) <;> rfl

private def compress (s : Bool) (q : octa × DiskI) : octa :=
  let p := q.1.val
  let t := q.2.val
  ⟨(t*p.1,t*p.2.1,sign s (1-t*(|p.1|+|p.2.1|))),by
    have hs : |p.1| + |p.2.1| + |p.2.2| = 1 := q.1.property
    have ht : 0 ≤ t := q.2.property.1
    have hl : t*(|p.1|+|p.2.1|) ≤ 1 := (mul_le_of_le_one_right ht
      (by linarith [abs_nonneg p.2.2])).trans q.2.property.2
    change |t*p.1| + |t*p.2.1| + |sign s (1-t*(|p.1|+|p.2.1|))| = 1
    rw [abs_sign,abs_of_nonneg (sub_nonneg.mpr hl),abs_mul,abs_mul,abs_of_nonneg ht]
    ring⟩

private theorem compress_cont (s : Bool) : Continuous (compress s) := by
  unfold compress sign
  cases s <;> simp <;> fun_prop

private theorem compress_zero (s : Bool) (p q : octa) :
    compress s (p,0) = compress s (q,0) := by
  apply Subtype.ext
  simp [compress]

private theorem compress_one (s : Bool) (p : octa) (h : sign s |p.val.2.2| = p.val.2.2) :
    compress s (p,1) = p := by
  have hs : |p.val.1| + |p.val.2.1| + |p.val.2.2| = 1 := p.property
  apply Subtype.ext
  simp only [compress,Set.Icc.coe_one,one_mul]
  exact Prod.ext rfl (Prod.ext rfl ((congrArg (sign s) (by linarith)).trans h))

variable {X ι : Type} [TopologicalSpace X] (C : BitCover X ι)

theorem has_octa {f : octa → X} (cf : Continuous f) : C.HasBits f := by
  let : CompactSpace octa := radialHomeo.compactSpace
  have lift (s : Bool) : C.HasBits (fun p : octa => f (compress s (p,1))) := by
    apply C.homotopy (f ∘ compress s) (cf.comp (compress_cont s)) (t := 0) _ 1
    have e : (fun p : octa => (f ∘ compress s) (p,0)) =
        (fun _ => f (compress s (equator true 0,0))) :=
      funext fun p => congrArg f (compress_zero s p _)
    rw [e]
    exact C.has_const _
  apply halves continuous_subtypeVal.snd.snd equator_conn _ _ (lift true) (lift false)
  · intro y hy
    exact congrArg f (compress_one true _ (abs_of_nonneg hy))
  · intro y hy
    exact congrArg f (compress_one false _ (by change -|y.val.2.2| = y.val.2.2; rw [abs_of_nonpos hy,neg_neg]))

end SurfaceExact.BitCover
