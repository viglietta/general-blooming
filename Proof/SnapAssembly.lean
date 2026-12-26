import SnapRecords
import QuantCompact

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane TriangleTree.Deform Quant Grid
open scoped Classical
variable {α : Type}

def assign (g : α → V) : List (α × V) → α → V
  | [], i => g i
  | (j,x)::ps, i => if i=j then x else assign g ps i

variable {g : α → V} {ps : List (α × V)}

theorem assign_mem (i : α) : assign g ps i = g i ∨ (i,assign g ps i) ∈ ps := by
  induction ps with
  | nil => exact Or.inl rfl
  | cons x t ih =>
    obtain ⟨j,y⟩ := x
    rw [assign]
    split
    · rename_i e
      exact Or.inr (by simp [e])
    exact ih.imp_right (List.mem_cons_of_mem _)

theorem assign_points (g : α → V) (nodup : (ps.map Prod.fst).Nodup) :
    ∀ w ∈ ps, w.2 = assign g ps w.1 := by
  induction ps with
  | nil => simp
  | cons x t ih =>
    obtain ⟨j,y⟩ := x
    simp only [List.map_cons,List.nodup_cons] at nodup
    intro w hw
    rcases List.mem_cons.mp hw with rfl|m
    · simp [assign]
    have h : w.1 ≠ j := fun e => nodup.1 (e ▸ List.mem_map_of_mem (f:=Prod.fst) m)
    rw [assign,ite_eq_right h]
    exact ih nodup.2 w m

def base (a b c d : α) (s : Boundary) : List (α × V) :=
  [(a,s.a),(b,s.b),(c,s.c),(d,s.d)]

def Placed (s : Boundary) (a b c d : α) (h : α → V) :=
  s.a = h a ∧ s.b = h b ∧ s.c = h c ∧ s.d = h d

variable {e B p H : ℕ} {f : α → R} {a b c d : α} {t u : Tagged α}

def Branch (f : α → R) (H : ℕ) (a b c d : α) (t : Tagged α) :=
  t.proper ∧ t.free a ∧ t.free b ∧ t.free c ∧ t.free d ∧ depth (t.read f) ≤ H

def amount (B p H : ℕ) := rootBits (stableAllowance B p H) (B+2)

theorem point_bound {s : Boundary} {ε : ℝ} {i : α × V} {P : Instructions} {K L : ℕ}
    (ok : Realizes s ε K (t.read f) P) (h : i ∈ t.points s P) (ss : s.Small L)
    (le : K ≤ L) (hh : depth (t.read f) ≤ H) :
    Bound ((2^H)^32 * (L+1)) i.2 := by
  obtain ⟨ts,d,v,z⟩ := Tagged.traced ok i h
  have b := short_trail (N:=2^H) (Nat.pow_le_pow_right (by decide) (d.trans hh)) ss
    (fun x m => (v x m).mono le)
  rcases z with z|z
  · rw [z]; exact b.2.1
  · rw [z]; exact b.2.2.2.1

def jointPoints (g : α → V) (B p H : ℕ) (t u : Tagged α) (a b c d : α) : α → V :=
  let s := fixedStart g B p H a b c d
  let P := instructions g (stableAllowance B p H) t a b c d
  let Q := instructions g (stableAllowance B p H) u a b c d
  assign g (base a b c d s ++ t.points s P ++ u.points s Q)

set_option maxHeartbeats 600000 in
theorem two_sides (r : Robust e B p f g) (hd : Four.distinct (a,b,c,d))
    (left : Branch f H a b c d t) (right : Branch f H a b c d u)
    (distinct : ([a,b,c,d] ++ t.keys ++ u.keys).Nodup) :
    let s := fixedStart g B p H a b c d
    let h := jointPoints g B p H t u a b c d
    s.Valid ∧ Placed s a b c d h ∧
      t.built s h (instructions g (stableAllowance B p H) t a b c d) ∧
      u.built s h (instructions g (stableAllowance B p H) u a b c d) ∧
      (∀ i, dist (lift (h i)) (f i) < step (stableBits B p) + step e) ∧
      (∀ i, Bound (max (B+1+p) ((2^H)^32 * (amount B p H+1))) (h i)) ∧
      General (lift ∘ h) ∧ ∀ scaleFactor : ℝ, 0 < scaleFactor → General (fun i => scaleFactor • lift (h i)) := by
  let s := fixedStart g B p H a b c d
  obtain ⟨v,w,z,R⟩ := stable_compact r hd H
  obtain ⟨lt,la,lb,lc,ld,lh⟩ := left
  obtain ⟨ut,ua,ub,uc,ud,uh⟩ := right
  have L := R t lt la lb lc ld lh
  have U := R u ut ua ub uc ud uh
  let P := instructions g (stableAllowance B p H) t a b c d
  let Q := instructions g (stableAllowance B p H) u a b c d
  let ds := base a b c d s ++ t.points s P ++ u.points s Q
  have good : (ds.map Prod.fst).Nodup := by
    unfold ds P Q
    rw [List.map_append,List.map_append,Tagged.point_labels L,Tagged.point_labels U]
    exact distinct
  let h := assign g ds
  have hh : ∀ i ∈ ds, i.2 = h i.1 := assign_points g good
  have slim : stableAllowance B p H ≤ amount B p H := by
    unfold amount rootBits width level
    omega
  have near (i) : dist (lift (h i)) (lift (g i)) ≤ step (stableBits B p) := by
    rcases assign_mem (g:=g) (ps:=ds) i with eq|m
    · simp only [h,eq,dist_self]; exact (step_pos _).le
    change (i,h i) ∈ ds at m
    simp only [ds,List.mem_append] at m
    rcases m with (m|m)|m
    · simp only [base,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
      obtain ⟨A,B',C,D⟩ := z
      rcases m with ⟨rfl,y⟩|⟨rfl,y⟩|⟨rfl,y⟩|⟨rfl,y⟩ <;> rw [y]
      · exact A.le
      · exact B'.le
      · exact C.le
      · exact D.le
    · exact (Tagged.point_close L _ m).le
    · exact (Tagged.point_close U _ m).le
  refine ⟨v,?_,Tagged.assembled L h ?_,Tagged.assembled U h ?_,?_,?_,r.general near,fun _ pos i di => left_ne_zero_of_mul (r.sign_dilated near pos di).1.ne'⟩
  · exact ⟨hh (a,s.a) (by simp [ds,base]),hh (b,s.b) (by simp [ds,base]),
      hh (c,s.c) (by simp [ds,base]),hh (d,s.d) (by simp [ds,base])⟩
  · exact fun i m => hh i (List.mem_append_left _ (List.mem_append_right _ m))
  · exact fun i m => hh i (List.mem_append_right _ m)
  · intro i
    exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt (near i) (r.close i))
  intro i
  change Bound _ (h i)
  rcases assign_mem (g:=g) (ps:=ds) i with eq|m
  · rw [show h i = g i from eq]; exact (r.height i).mono (le_max_left _ _)
  apply Bound.mono _ (le_max_right _ _)
  change (i,h i) ∈ ds at m
  simp only [ds,List.mem_append] at m
  rcases m with (m|m)|m
  · have op : amount B p H ≤ (2^H)^32 * (amount B p H + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    simp only [base,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    obtain ⟨A,B',C,D,_⟩ := w.mono op
    rcases m with ⟨_,y⟩|⟨_,y⟩|⟨_,y⟩|⟨_,y⟩ <;> rw [y] <;> assumption
  · exact point_bound L m w slim (by rw [Tagged.depth_eq _ _ f]; exact lh)
  · exact point_bound U m w slim (by rw [Tagged.depth_eq _ _ f]; exact uh)

#print axioms two_sides
end SaddleMount.TrianglePair.Approx
end
