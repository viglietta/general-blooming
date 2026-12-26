import SolverFanJointLift

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open Book.Spine
open Crossing (transport placed)

variable {f : Face} {p n : Point}

theorem in_plane (m : 0 < size f)
    (h : turn (edge f) (radial f) (p-f.hi) = 0) :
    ∃ w, p = f.atPoint w := by
  let e := edge f
  let r := radial f
  let l := p-f.hi
  let b := ip (wedge e r) (wedge l r)
  have g : area e r • l = side e r l • r + b • e + turn e r l • wedge e r :=
    resolve e r (wedge e r) l
  have ht : turn e r l = 0 := h
  rw [ht,zero_smul,add_zero] at g
  have z : area e r ≠ 0 := m.ne'
  let w : Weights := ⟨(area e r)⁻¹ * side e r l, (area e r)⁻¹ * b⟩
  refine ⟨w,?_⟩
  suffices eq : p - f.hi = f.atPoint w - f.hi by
    simpa only [sub_add_cancel] using congrArg (fun q => q + f.hi) eq
  unfold w
  rw [bary]
  change l = ((area e r)⁻¹ * side e r l) • r + ((area e r)⁻¹ * b) • e
  rw [← smul_smul,← smul_smul,← smul_add,← g,inv_smul_smul₀ z]

theorem in_shared_plane {c : ℝ} (m : 0 < size f) (nz : 0 < Book.Spine.sq n)
    (a : ip n f.apex = c) (b : ip n f.lo = c) (d : ip n f.hi = c)
    (h : ip n p = c) : ∃ w, p = f.atPoint w := by
  have v {x : Point} (k : ip n x = c) : ip (x-f.hi) n = 0 := by
    rw [ip_swap]
    have t : ip n (x-f.hi) = ip n x - ip n f.hi := by simp [ip]; ring
    rw [t,k,d,sub_self]
  have u := congrArg (fun y => ip y n) (resolve (edge f) (radial f) n (p-f.hi))
  have lo : ip (edge f) n = 0 := v b
  have high : ip (radial f) n = 0 := v a
  rw [ip_sum,ip_sum,ip_scale,ip_scale,ip_scale,ip_scale,v h,lo,high,
    mul_zero,mul_zero,mul_zero,zero_add,zero_add] at u
  exact in_plane m ((mul_eq_zero.mp u.symm).resolve_right nz.ne')

theorem in_level {z : ℝ} (m : 0 < size f)
    (a : f.apex.2.2 = z) (b : f.lo.2.2 = z) (d : f.hi.2.2 = z)
    (h : p.2.2 = z) : ∃ w, p = f.atPoint w := by
  apply in_shared_plane (n := (0,0,1)) (c := z) m
  · norm_num [Book.Spine.sq,ip]
  all_goals simp [ip,a,b,d,h]

theorem in_transport (L : Placement) (h : ∃ w, p = f.atPoint w) :
    ∃ w, L.f p = (transport L f).atPoint w := by
  obtain ⟨w,h⟩ := h
  exact ⟨w,by rw [placed,h]⟩

#print axioms in_shared_plane
end TriangleTree.Blade.Joint
