import StripSourceCarry

namespace SaddleMount.Strip.Source
open EffectivePlane ExplicitNormal Develop

def anchor (a n : Plane) := a.2 • a.1 + n.2 • n.1
def rootHinge (a n : Plane) (r : ℚ) : Hinge := ⟨anchor a n,a.1,(fresh r a n).1⟩

variable {a b n : Plane} {r : ℚ}

theorem anchor_eval (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) (r : ℚ) :
    dot a.1 (anchor a n) = a.2 ∧ dot (fresh r a n).1 (anchor a n) = (fresh r a n).2 := by
  have e : dot a.1 (anchor a n) = a.2 := by
    rw [dot_comm,anchor,dot_add,dot_scale,dot_scale,ha,hp]; ring
  have d : dot n.1 (anchor a n) = n.2 := by
    rw [dot_comm,anchor,dot_add,dot_scale,dot_scale,hn,dot_comm a.1,hp]; ring
  exact ⟨e,by
    simp only [fresh,Prod.fst_add,Prod.smul_fst,dot_add,dot_scale,e,d,Prod.snd_add,
      Prod.smul_snd,smul_eq_mul]⟩

theorem advance_base (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) (hr : 1 ≤ r^2) :
    advance (rootHinge a n r) a = fresh r a n := by
  obtain ⟨hb,ne,_⟩ := turn ha hn hp hr
  obtain ⟨e,d⟩ := anchor_eval ha hn hp r
  simp only [advance,rootHinge,rotate_normal ha hb (sum_ne ne),dot_sub,d,e]
  simp

theorem advance_tangent (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) (hr : 1 ≤ r^2) {p : Plane} (h : dot p.1 a.1 = 0) :
    advance (rootHinge a n r) p = rotatePlane a (fresh r a n) p := by
  obtain ⟨hb,ne,_⟩ := turn ha hn hp hr
  obtain ⟨e,d⟩ := anchor_eval ha hn hp r
  have z : dot (pole a (fresh r a n)).1 (anchor a n) = (pole a (fresh r a n)).2 := by
    rw [pole_eq,Prod.smul_fst,Prod.fst_add,dot_scale,dot_add,e,d,Prod.smul_snd,Prod.snd_add]
    rfl
  have y := rotatePlane_tangent (a:=a) (b:=fresh r a n) (c:=p) ne h
  simp only [advance,rootHinge,←y]
  refine Prod.ext rfl ?_
  simp only [rotatePlane,Prod.fst_sub,Prod.smul_fst,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,
    dot_sub,dot_scale,z]
  ring

theorem push_snoc (ps : List Plane) (a b n : Plane) :
    push (ps++[b]) a n = rotatePlane (last ps a) b (push ps a n) := by
  induction ps generalizing a n with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,push,ih]; rfl

theorem last_snoc (ps : List Plane) (a b : Plane) : last (ps++[b]) a = b := by
  induction ps generalizing a with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,last,ih]

variable {m : ℕ}

def reverseIndex {i m : ℕ} (h : i ≤ m) (j : Fin i) : Fin m := ⟨i-1-j.val,by omega⟩

def hinges (a : Plane) (p : Fin m → Plane) (u : Fin m → ℚ) (i : ℕ) (h : i ≤ m) :=
  List.ofFn fun j : Fin i => rootHinge a (p (reverseIndex h j)) (u (reverseIndex h j))

theorem hinges_cons (a : Plane) (p : Fin m → Plane) (u : Fin m → ℚ)
    {i : ℕ} (h : i < m) :
    hinges a p u (i+1) h =
      rootHinge a (p ⟨i,h⟩) (u ⟨i,h⟩) :: hinges a p u i h.le := by
  rw [hinges,List.ofFn_succ,hinges]
  have z : reverseIndex (show i+1 ≤ m from h) 0 = ⟨i,h⟩ := by
    apply Fin.ext; simp [reverseIndex]
  have w : ∀ j : Fin i, reverseIndex (show i+1 ≤ m from h) j.succ = reverseIndex h.le j := by
    intro j
    apply Fin.ext
    simp only [reverseIndex,Fin.val_succ]
    omega
  simp only [z,w]

theorem carry_supports {p : Fin m → Plane} {u : Fin m → ℚ} (ha : dot a.1 a.1 = 1)
    (unit : ∀ j, dot (p j).1 (p j).1 = 1) (perp : ∀ j, dot (p j).1 a.1 = 0)
    (hr : ∀ j, 1 ≤ (u j)^2) {i : ℕ} (hi : i ≤ m) :
    let l := hinges a p u i hi
    let bs := supports a p u i
    carryPlanes l a = last bs a ∧
    ∀ c : Plane, dot c.1 a.1 = 0 → carryPlanes l c = push bs a c := by
  induction i with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ i ih =>
    let j : Fin m := ⟨i,hi⟩
    obtain ⟨l,z⟩ := ih (by omega)
    have f : carryPlanes (hinges a p u i (by omega)) (fresh (u j) a (p j)) =
        next (supports a p u i) a (p j) (u j) := by
      rw [carry_fresh,l,z (p j) (perp j)]; rfl
    rw [hinges_cons,supports]
    simp only [dite_eq_left (show i < m from hi)]
    constructor
    · rw [carryPlanes,advance_base ha (unit j) (perp j) (hr j),f,last_snoc]
    · intro c hc
      rw [carryPlanes,advance_tangent ha (unit j) (perp j) (hr j) hc,
        carry_turn,l,f,z c hc,push_snoc]

def frontPlanes (a : Plane) (p : Fin m → Plane) (u : Fin m → ℚ) : List Plane :=
  List.ofFn fun j : Fin m => direct (hinges a p u (j.val+1) j.isLt) a

theorem front_eq {p : Fin m → Plane} {u : Fin m → ℚ} (ha : dot a.1 a.1 = 1)
    (unit : ∀ j, dot (p j).1 (p j).1 = 1) (perp : ∀ j, dot (p j).1 a.1 = 0)
    (hr : ∀ j, 1 ≤ (u j)^2) : frontPlanes a p u = supports a p u m := by
  let f := fun j : Fin m => direct (hinges a p u (j.val+1) j.isLt) a
  have g (i : ℕ) (hi : i ≤ m) :
      List.ofFn (fun j : Fin i => f (j.castLE hi)) = supports a p u i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.ofFn_succ',show (fun j : Fin i => f (j.castSucc.castLE hi)) =
        (fun j : Fin i => f (j.castLE (by omega))) from rfl,ih (by omega)]
      have w := (carry_supports ha unit perp hr hi).1
      rw [supports] at w ⊢
      simp only [dite_eq_left (show i < m from hi),last_snoc] at w ⊢
      have q : f ((Fin.last i).castLE hi) = next (supports a p u i) a (p ⟨i,hi⟩) (u ⟨i,hi⟩) :=
        (direct_eq _ a).trans w
      rw [q,List.concat_eq_append]
  exact g m (le_refl m)

#print axioms front_eq
#print axioms carry_supports
end SaddleMount.Strip.Source
