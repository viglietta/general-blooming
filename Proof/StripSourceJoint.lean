import StripSourceBox

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane ExplicitNormal
open EffectivePlane (residual)

variable {C : Chain} {s : ℝ} {right : Bool} {m : ℕ} {δ : ℝ} {x y : R}
  {a b n : Plane} {k : ℕ}

def bounded (C : Chain) : List Plane → Plane → (R → R) → Prop
  | [], _, _ => True
  | b::bs, a, f =>
    (∃ q : R, residual a q = 0 ∧ residual b q = 0 ∧ box (6*C.T) (f q)) ∧
      bounded C bs b (f ∘ develop a b)

theorem box_dist (u : box (6*C.T) x) (v : box (6*C.T) y) :
    SaddleShell.sqDist x y ≤ (32*C.T)^2 := by
  have e {p q : ℝ} (l : |p| ≤ 6*C.T) (r : |q| ≤ 6*C.T) : (p-q)^2 ≤ (12*C.T)^2 := by
    have h := (abs_sub _ _).trans ((add_le_add l r).trans (le_of_eq (by ring : 6*C.T+6*C.T = 12*C.T)))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold SaddleShell.sqDist
  linarith only [e u.1 v.1,e u.2.1 v.2.1,e u.2.2 v.2.2,sq_nonneg C.T]

theorem bounded_link (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    {f : R → R} (g : bounded C bs a f)
    (rig : ∀ x y, SaddleShell.sqDist (f x) (f y) = SaddleShell.sqDist x y)
    {p x : R} (l : box (6*C.T) (f p)) (t : box (6*C.T) (f (unfoldPoint bs a x))) :
    linked (32*C.T) bs a p x := by
  induction bs generalizing a f p with
  | nil => exact ((rig p x).symm.trans_le (box_dist l t))
  | cons b bs ih =>
    obtain ⟨⟨q,hq,hr,bq⟩,rest⟩ := g
    refine ⟨q,hq,hr,(rig p q).symm.trans_le (box_dist l bq),
      ih h.1 h.2.2.2 rest ?_ ?_ t⟩
    · intro u v
      exact (rig _ _).trans (develop_rigid ha h.1 h.2.1 u v)
    · simpa only [Function.comp_apply,develop_fixes hq hr] using bq

theorem close_link (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (g : bounded C bs a id) (p : box (5*C.T) y) (u : close (tolerance k/16) (unfoldPoint bs a x) y)
    (big : C.T ≤ 2^k) : linked (32*C.T) bs a 0 x := by
  have t := C.T_gt
  apply bounded_link bs ha h g (fun _ _ => rfl)
  · simp [box]
    linarith
  · exact box_mono (box_close p u) (by linarith only [tol_small big,C.short,t])

theorem source_joint (H : Pair.Small s) (w : C.w = s^40) (A : Cuts C m) (j : Fin m)
    (big : C.T ≤ 2^k) (bs : List Plane) (count : bs.length = j.val)
    (ha : dot a.1 a.1 = 1) (h : bends 4 bs a) (g : bounded C bs a id)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (line : lineClose C s right (tolerance k) n)
    (hb : dot b.1 b.1 = 1) (ne : (last bs a).1 ≠ -b.1) (diff : (last bs a).1 ≠ b.1)
    (hx : residual (last bs a) x = 0) (hy : residual (last bs a) y = 0)
    (fx : residual b x = 0) (fy : residual b y = 0)
    (dx : close (tolerance k/16) (unfoldPoint bs a x) (atOffset s right A j (-tolerance k)))
    (dy : close (tolerance k/16) (unfoldPoint bs a y) (atOffset s right A j (tolerance k))) :
    let v := last bs a
    let c := path bs a (fresh (parameter k) a n)
    let d := child v b c
    det v b c ≠ 0 ∧ det v b d ≠ 0 ∧ det v c d ≠ 0 ∧ det b c d ≠ 0 ∧
      (∃ t ∈ Set.Ioo (0:ℝ) 1, (1-t) • x + t • y = lift (meet v b c)) ∧
      meet v b d = meet v b c ∧ (∀ s : ℚ, rear v b d s = rear v b c s) := by
  have p := tol_positive k
  have q : |tolerance k| ≤ C.w := by rw [abs_of_pos p]; exact tol_small big
  have u := offset_box H w right A j (by rwa [abs_neg] : |-tolerance k| ≤ C.w)
  have v := offset_box H w right A j q
  have hx' := abs_le.mp (transfer hn u dx line)
  have hy' := abs_le.mp (transfer hn v dy line)
  obtain ⟨_,_,lo,hi,d⟩ := offset_bounds s right A j big
  apply rim_joint bs ha h hn hp (by linarith only [parameter_large k] : 2 ≤ parameter k)
    hb ne diff (by linarith only [C.T_pos] : 0 ≤ 32*C.T)
    (close_link bs ha h g u dx big) (close_link bs ha h g v dy big) hx hy fx fy
  · rw [count]
    linarith only [hx',lo,d,p]
  · rw [count]
    linarith only [hy',hi,d,p]

#print axioms source_joint
end SaddleMount.Strip.Source
end
