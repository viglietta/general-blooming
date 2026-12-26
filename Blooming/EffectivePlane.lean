import ExplicitNormal

namespace SaddleMount.EffectivePlane
open ExplicitNormal

def seed (n x : V) : V := if dot n x ≤ 0 then n else -n

def snap (n x : V) : V := reflect (seed n x - x) (seed n x)

def project (v x : V) : V := x - (dot x v / dot v v) • v

def transmit (n v x : V) : V := snap n (project v x)

def free (x : V) : V := snap (1,0,0) x

section Exact
variable {n x v : V}

theorem seed_sign (n x : V) : dot (seed n x) x ≤ 0 := by
  have neg : dot (-n) x = - dot n x := by simp [dot]; ring
  unfold seed
  split
  · assumption
  · rw [neg]; linarith

theorem seed_unit (hn : dot n n = 1) (x : V) :
    dot (seed n x) (seed n x) = 1 := by
  unfold seed
  split
  · exact hn
  · simpa [dot] using hn

theorem denominator (hn : dot n n = 1) (x : V) :
    1 ≤ dot (seed n x - x) (seed n x - x) := by
  have h : 0 ≤ dot x x := by
    by_cases hx : x = 0
    · simp [hx,dot]
    · exact (positive hx).le
  rw [dot_sub,dot_comm (seed n x),dot_sub,dot_comm x (seed n x - x),dot_sub,
      dot_comm x (seed n x),seed_unit hn]
  linarith [seed_sign n x]

theorem seed_ne (hn : dot n n = 1) (x : V) : seed n x - x ≠ 0 := by
  intro e
  have h := denominator hn x
  rw [e] at h
  norm_num [dot] at h

theorem snap_unit (hn : dot n n = 1) (x : V) : dot (snap n x) (snap n x) = 1 :=
  reflect_unit (seed_ne hn x) (seed_unit hn x)

theorem free_unit (x : V) : dot (free x) (free x) = 1 :=
  snap_unit (by norm_num [dot]) x

theorem snap_incident (hn : dot v n = 0) (hx : dot v x = 0) : dot v (snap n x) = 0 := by
  have h : dot v (seed n x) = 0 := by
    unfold seed
    split
    · exact hn
    · simp [dot] at hn ⊢; linarith
  apply reflect_perp _ h
  rw [dot_comm,dot_sub,dot_comm (seed n x),dot_comm x,h,hx,sub_zero]

theorem project_incident (hv : v ≠ 0) (x : V) : dot v (project v x) = 0 := by
  rw [dot_comm,project,dot_sub,dot_scale,div_mul_cancel₀ _ (positive hv).ne',sub_self]

theorem transmitted (hn : dot n n = 1) (hv : v ≠ 0) (hp : dot v n = 0) (x : V) :
    dot (transmit n v x) (transmit n v x) = 1 ∧ dot v (transmit n v x) = 0 :=
  ⟨snap_unit hn _,snap_incident hp (project_incident hv x)⟩

def pencil (n p q x : V) : V × ℚ :=
  let w := transmit n (q-p) x
  (w,dot p w)

theorem seam (hn : dot n n = 1) {p q : V} (hne : q ≠ p) (hp : dot p n = dot q n)
    (x : V) :
    let f := pencil n p q x
    dot f.1 f.1 = 1 ∧ dot p f.1 = f.2 ∧ dot q f.1 = f.2 := by
  have t := transmitted hn (sub_ne_zero.mpr hne) (by rw [dot_sub,hp,sub_self]) x
  exact ⟨t.1,rfl,sub_eq_zero.mp ((dot_sub q p _).symm.trans t.2)⟩

theorem snap_dist (hn : dot n n = 1) (x : V) :
    distSq (snap n x) x ≤ (1-dot x x)^2 := by
  let a := seed n x
  let k := a - x
  have h : 1 ≤ dot k k := denominator hn x
  have hp : 0 < dot k k := by linarith
  have id : dot k k - 2 * dot a k = dot x x - 1 := by
    unfold k
    rw [dot_sub,dot_comm a (a-x),dot_sub,dot_comm x (a-x),dot_sub,dot_comm x a]
    have e : dot a a = 1 := seed_unit hn x
    linarith
  have eq : snap n x - x = ((dot x x - 1) / dot k k) • k := by
    change (a - (2 * dot a k / dot k k) • k) - x = _
    rw [sub_right_comm,← id,sub_div,div_self hp.ne',sub_smul,one_smul]
  apply le_of_mul_le_mul_left _ hp
  rw [distSq,eq,dot_scale,dot_comm k (_ • k),dot_scale]
  calc
    _ = (1-dot x x)^2 := by field_simp; ring
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) h

end Exact

#print axioms seam
#print axioms snap_dist
end SaddleMount.EffectivePlane
