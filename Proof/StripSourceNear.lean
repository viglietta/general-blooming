import StripSourceActual

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane ExplicitNormal
open EffectivePlane (residual)

variable {C : Chain} {s : ℝ} {m : ℕ} {δ : ℝ} {x y z : R}
  {a b n : Plane} {k : ℕ}

theorem close_triangle {d e : ℝ} (f : close d x y) (g : close e y z) : close (d+e) x z := by
  have h {u v w : ℝ} (p : |u-v| ≤ d) (q : |v-w| ≤ e) : |u-w| ≤ d+e :=
    (abs_sub_le _ _ _).trans (add_le_add p q)
  exact ⟨h f.1 g.1,h f.2.1 g.2.1,h f.2.2 g.2.2⟩

theorem close_convex (f : close δ x z) (g : close δ y z)
    {t : ℝ} (p : t ∈ Set.Ioo (0:ℝ) 1) : close δ ((1-t) • x + t • y) z := by
  have h {u v w : ℝ} (f : |u-w| ≤ δ) (g : |v-w| ≤ δ) :
      |(1-t)*u + t*v - w| ≤ δ := by
    rw [show (1-t)*u + t*v - w = (1-t)*(u-w)+t*(v-w) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos p.1,abs_of_pos (sub_pos.mpr p.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr p.2.le))
      (mul_le_mul_of_nonneg_left g p.1.le)).trans (le_of_eq (by ring))
  exact ⟨h f.1 g.1,h f.2.1 g.2.1,h f.2.2 g.2.2⟩

theorem unfold_mix (bs : List Plane) (a : Plane) (x y : R) (t : ℝ) :
    unfoldPoint bs a ((1-t) • x + t • y) =
      (1-t) • unfoldPoint bs a x + t • unfoldPoint bs a y := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    rw [unfoldPoint,unfoldPoint,unfoldPoint,ih]
    generalize unfoldPoint bs b x = u
    generalize unfoldPoint bs b y = v
    have e (p : Plane) :
        residual p ((1-t) • u + t • v) = (1-t)*residual p u + t*residual p v := by
      simp [EffectivePlane.residual,inner]; ring
    simp only [develop,e]
    ext <;> simp <;> ring

theorem mark_near (H : Pair.Small s) (right : Bool)
    (A : Cuts C m) (j : Fin m) (δ : ℝ) :
    close (2*|δ|) (atOffset s right A j δ) (mark s right A j (C.exit (A.mark j))) := by
  let i := A.mark j
  let u := C.exit i
  let x := C.cut i u
  let y := -C.T*u
  let d := -(FreeNet.Distributed.DividerSpine.slope C.I (i+1) + C.adjust i)*C.w*δ
  have hi : i < C.n := A.within j
  have h : |d| ≤ |δ| := by
    have p : 0 ≤ FreeNet.Distributed.DividerSpine.slope C.I (i+1) + C.adjust i :=
      add_nonneg (C.slope_bound hi).1 (C.adj_pos hi).le
    have e : FreeNet.Distributed.DividerSpine.slope C.I (i+1) + C.adjust i ≤ C.T := by
      have v := C.slope_bound hi
      have k : ((i.succ:ℕ):ℝ) ≤ C.n := by exact_mod_cast (show i.succ ≤ C.n from hi)
      exact le_of_lt (by linarith only [v,k,C.adjust_bounds hi,C.big,Nat.cast_nonneg (α:=ℝ) C.n])
    unfold d
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg p,abs_of_pos C.width]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul_of_nonneg_right e C.width.le).trans_eq C.T_mul)
  have dx : C.cut i (u+C.w*δ) = x+d := by
    unfold x d Chain.cut
    ring
  have dy : -C.T*(u+C.w*δ) = y+(-δ) := by
    unfold y
    linarith only [congrArg (fun p => p*δ) C.T_mul]
  have f {x y a b : ℝ} (p : |a| ≤ |δ|) (q : |b| ≤ |δ|) :
      close (2*|δ|) (x+a,y+b,1/s^3+s^10*((x+a)-(y+b))) (x,y,1/s^3+s^10*(x-y)) := by
    simp only [close,box,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,add_sub_add_left_eq_sub]
    refine ⟨by linarith only [p,abs_nonneg δ],by linarith only [q,abs_nonneg δ],?_⟩
    rw [←mul_sub,show (x+a-(y+b))-(x-y) = a-b by ring,abs_mul,abs_of_pos (pow_pos H.pos _)]
    have l : s^10 ≤ 1 := by simpa using H.mono (i:=10) (j:=0) (by decide)
    exact (mul_le_of_le_one_left (abs_nonneg _) l).trans
      ((abs_sub _ _).trans ((add_le_add p q).trans (le_of_eq (two_mul _).symm)))
  rw [atOffset,mark_eq,mark_eq,dx,dy]
  cases right
  · exact f h (abs_neg _).le
  · exact f (abs_neg _).le h

variable {right : Bool} {A : Cuts C m}

def Traces (s : ℝ) (right : Bool) (A : Cuts C m) (k : ℕ)
    (bs : List Plane) (a : Plane) (f : R → R) (base : ℕ := 0) :=
  ∀ (ps : List Plane) (b : Plane) (qs : List Plane), bs = ps ++ b::qs →
    ∃ (j : Fin m) (x y : R), base + ps.length = j.val ∧
      dot b.1 b.1 = 1 ∧ (last ps a).1 ≠ -b.1 ∧ (last ps a).1 ≠ b.1 ∧
      residual (last ps a) x = 0 ∧ residual (last ps a) y = 0 ∧
      residual b x = 0 ∧ residual b y = 0 ∧
      close (tolerance k/16) (f (unfoldPoint ps a x)) (atOffset s right A j (-tolerance k)) ∧
      close (tolerance k/16) (f (unfoldPoint ps a y)) (atOffset s right A j (tolerance k))

theorem traces_bounded {bs : List Plane} {base : ℕ} {f : R → R} (good : Ready s right A k)
    (h : Traces s right A k bs a f base) : bounded C bs a f := by
  induction bs generalizing a f base with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨j,x,y,_,_,_,_,_,hy,_,fy,_,dy⟩ := h [] b bs rfl
    have u : |tolerance k| ≤ C.w := by rw [abs_of_pos (tol_positive k)]; exact tol_small good.2.2.1
    have v := offset_box good.2.1 good.1 right A j u
    refine ⟨⟨y,hy,fy,box_mono (box_close v dy) ?_⟩,ih (base:=base+1) ?_⟩
    · linarith only [tol_small good.2.2.1,C.short,C.T_gt]
    · intro ps w qs e
      obtain ⟨j,x,y,sz,hb,hne,hf,px,py,qx,qy,zx,zy⟩ := h (b::ps) w qs (by rw [e]; rfl)
      exact ⟨j,x,y,by rw [←sz,List.length_cons]; omega,hb,hne,hf,px,py,qx,qy,zx,zy⟩

theorem bends_prefix (ps qs : List Plane) (h : bends 4 (ps++qs) a) : bends 4 ps a := by
  induction ps generalizing a with
  | nil => trivial
  | cons b ps ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem near_exit (H : Pair.Small s) (j : Fin m) {δ : ℝ} (e : |δ| = tolerance k)
    (p : close (tolerance k/16) x (atOffset s right A j δ)) :
    close (3*tolerance k) x (SaddleKin.coords (C.onto s (A.endPoint right j))) := by
  apply box_mono (close_triangle p (mark_near H right A j δ))
  rw [e]
  linarith only [tol_positive k]

def Seams (s : ℝ) (right : Bool) (A : Cuts C m) (k : ℕ) (bs : List Plane) (a n : Plane) :=
  ∀ (ps : List Plane) (b : Plane) (qs : List Plane), bs = ps ++ b::qs →
    let v := last ps a
    let c := path ps a (fresh (parameter k) a n)
    let d := child v b c
    ∃ j : Fin m, ps.length = j.val ∧
      det v b c ≠ 0 ∧ det v b d ≠ 0 ∧ det v c d ≠ 0 ∧ det b c d ≠ 0 ∧
      meet v b d = meet v b c ∧ (∀ t : ℚ, rear v b d t = rear v b c t) ∧
      close (3*tolerance k) (unfoldPoint ps a (lift (meet v b c)))
        (SaddleKin.coords (C.onto s (A.endPoint right j))) ∧
      (span (parameter k):ℝ)/2 < shift v c ((span (parameter k):ℝ)^2) ∧
      shift v c ((span (parameter k):ℝ)^2) < 3*(span (parameter k):ℝ)/2

theorem Ready.seams {bs : List Plane} (good : Ready s right A k)
    (ha : dot a.1 a.1 = 1) (h : bends 4 bs a) (t : Traces s right A k bs a id)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (line : lineClose C s right (tolerance k) n) :
    Seams s right A k bs a n := by
  intro ps b qs e v c d
  obtain ⟨j,x,y,sz,hb,hne,hf,px,py,qx,qy,zx,zy⟩ := t ps b qs e
  rw [zero_add] at sz
  have pref : Traces s right A k ps a id := by
    intro u w x eq
    exact t u w (x++b::qs) (by rw [e,eq,List.append_assoc,List.cons_append])
  have bend := bends_prefix ps (b::qs) (e ▸ h : bends 4 (ps++b::qs) a)
  obtain ⟨f,g,l,r,⟨i,u,q⟩,m₁,m₂⟩ :=
    source_joint good.2.1 good.1 A j good.2.2.1 ps sz ha bend (traces_bounded good pref)
      hn hp line hb hne hf px py qx qy zx zy
  refine ⟨j,sz,f,g,l,r,m₁,m₂,?_,?_⟩
  · have l := near_exit good.2.1 j (by rw [abs_neg,abs_of_pos (tol_positive k)]) zx
    have r := near_exit good.2.1 j (abs_of_pos (tol_positive k)) zy
    unfold v c
    rw [←q,unfold_mix]
    exact close_convex l r u
  · have budget := (good.2.2.2 j).2.2.2.2.2
    rw [←sz] at budget
    exact path_small ps ha hn hp bend (by positivity : (0:ℚ) ≤ 2*ps.length)
      (le_of_eq (by ring)) budget

#print axioms Ready.seams
#print axioms traces_bounded
#print axioms mark_near
#print axioms unfold_mix
end SaddleMount.Strip.Source
end
