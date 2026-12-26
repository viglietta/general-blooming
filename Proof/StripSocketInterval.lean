import StripSocketActualTime

namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane
open SaddleMount.Strip (parameter)
open SaddleMount.Strip.Source
set_option maxHeartbeats 250000

variable {m i u k : ℕ} {A : Plane} {pin : Fin m → Plane}

def shift (pin : Fin m → Plane) (k u i : ℕ) : Plane :=
  correctionAt pin k i - correctionAt pin k u

def skip (pin : Fin m → Plane) (u : ℕ) (j : Fin (m-u)) : Plane := pin ⟨u+j.val,by omega⟩

theorem range_shift (hu : u ≤ i) (hi : i ≤ m) :
    shift pin k u i = correctionAt (skip pin u) k (i-u) := by
  have t : ∀ b : ℕ, u+b ≤ m →
      driftSum pin (fun _ => crease k) (u+b) - driftSum pin (fun _ => crease k) u =
      driftSum (skip pin u) (fun _ => crease k) b := by
    intro b
    induction b with
    | zero => simp [driftSum]
    | succ b ih =>
      intro l
      rw [←Nat.add_assoc,driftSum,dite_eq_left (show u+b < m by omega),
        add_sub_right_comm,ih (by omega),driftSum.eq_2 (skip pin u) _ b,
        dite_eq_left (show b < m-u by omega)]
      rfl
  unfold shift correctionAt
  rw [←smul_sub,←t (i-u) (by omega),Nat.add_sub_of_le hu]

theorem Arm.interval (v : Arm m k A pin) (hu : u ≤ i) (hi : i ≤ m) :
    SmallCorrection k (shift pin k u i) := by
  rw [range_shift hu hi]
  have r : Arm (m-u) k A (skip pin u) :=
    ⟨v.base,fun j => v.unit _,fun j => v.surface _,fun j => v.bound _,
      (show ((m-u:ℕ):ℚ) ≤ m by exact_mod_cast (Nat.sub_le m u)).trans v.length,v.bits⟩
  exact r.small (by omega)

theorem Arm.shift_perp (v : Arm m k A pin) (u i : ℕ) :
    dot (shift pin k u i).1 A.1 = 0 := by
  simp only [shift,correctionAt,Prod.fst_sub,Prod.smul_fst,dot_sub,dot_scale,drift_perp v.surface,
    mul_zero,sub_self]

theorem Arm.interval_side (v : Arm m k A pin) {n : Plane} (hn : dot n.1 A.1 = 0) (u i : ℕ) :
    dot (n + shift pin k u i).1 A.1 = 0 := by
  rw [Prod.fst_add,dot_add,v.shift_perp,hn,add_zero]

#print axioms Arm.interval
end PairedInteger.Strip.Socket
