import KinematicRelease
import MountWhole

noncomputable section
namespace SaddleKin.Bridge

open SaddleMount FreeNet
variable {ρ : ℝ}

theorem core_budget (S : Pair.Small ρ) : 7*(1/ρ)*ρ^10 ≤ ρ^6 := by
  have h := S.pos
  rw [show 7*(1/ρ)*ρ^10 = 7*ρ^9 by field_simp]
  linarith [S.drop 9 6,pow_pos h 9]

theorem segment_mem (d : Side) (S : Pair.Small ρ) (i : ℕ) {t : ℝ}
    (ht : |t-center (1/ρ) (1/ρ^40) i| ≤ 1/2) :
    coords (d.centerPt (scale S) i t) ∈ convexHull ℝ (d.endpoints (scale S) i) := by
  let m := center (1/ρ) (1/ρ^40) i
  unfold Side.endpoints
  rw [convexHull_pair]
  have ⟨h₁,h₂⟩ := abs_le.mp ht
  refine ⟨1/2+m-t,1/2+t-m,?_,?_,by ring,?_⟩
  · unfold m; linarith
  · unfold m; linarith
  · cases d <;> ext <;> simp only [coords,Side.centerPt,Side.hinge,leftH,rightH,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,m,line] <;> ring

private theorem transfer (d : Side) (S : Pair.Small ρ) (i : ℕ)
    (lift : ℝ × ℝ → SaddleKin.V) {hinge core : Set (ℝ × ℝ)}
    (aff : ∀ x y : ℝ × ℝ, ∀ a b : ℝ, a+b = 1 →
      coords (lift (a • x + b • y)) = a • coords (lift x) + b • coords (lift y))
    (hinges : ∀ x ∈ hinge, coords (lift x) ∈ convexHull ℝ (d.endpoints (scale S) i))
    (orig : d.Core (scale S) i (lift (0,0)))
    (gen : ∀ x ∈ core, d.Core (scale S) i (lift x))
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (hinge ∪ core)) : d.Panel (scale S) i (lift x) := by
  let G : Set Space := {v | d.Core (scale S) i (point v)}
  let H := d.endpoints (scale S) i
  let W := convexHull ℝ (H ∪ G)
  have cg : Convex ℝ {v | coords (lift v) ∈ W} := by
    intro p hp q hq a b ha hb hab
    change coords (lift _) ∈ W
    rw [aff p q a b hab]
    exact (convex_convexHull ℝ _) hp hq ha hb hab
  have sub : hinge ∪ core ⊆ {v | coords (lift v) ∈ W} := by
    rintro v (hv|hv)
    · exact convexHull_mono (show H ⊆ H ∪ G from Set.subset_union_left) (hinges v hv)
    · exact subset_convexHull ℝ _ (Or.inr (show coords (lift v) ∈ G from gen v hv))
  have h : coords (lift x) ∈ W := convexHull_min sub cg hx
  exact d.hull_panel (scale S) i (G := G) ⟨coords (lift (0,0)),orig⟩ (fun _ hv => hv) h

variable (S : Pair.Small ρ) {k : ℕ} {p : Pair}

theorem left_hull (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ 1/ρ)
    (D₀ : p.Design ρ) (ei : p.i = k) (ek : p.k = 2*ρ^20*k)
    (eα : p.α = alpha p.k (ρ^10) ((Side.left.mount (scale S)).A k))
    {G : Set (ℝ × ℝ)}
    (core : ∀ x ∈ G, |x.1| ≤ 1/ρ ∧ x.2 ≤ ρ^6 ∧ p.lower x.1 ≤ x.2)
    {y z : ℝ} (h : (y,z) ∈ convexHull ℝ
      (Pair.segmentL ρ k ((Side.left.mount (scale S)).A k) ∪ G)) :
    Side.left.Panel (scale S) k ⟨p.x y z,y,z⟩ := by
  let A := (Side.left.mount (scale S)).A k
  let lift : ℝ × ℝ → V := fun q => ⟨p.x q.1 q.2,q.1,q.2⟩
  have plane (q : ℝ × ℝ) : leftPlane k (2*ρ^20*k) (ρ^10) A (lift q) := by
    simp only [leftPlane,lift,Pair.x,ei,eα,ek,A]
  have bounded (q : ℝ × ℝ) (hy : |q.1| ≤ 1/ρ) (hz : |q.2| ≤ ρ^6) :
      Side.left.Core (scale S) k (lift q) :=
    (Side.left.core_input (scale S) hk hk' (core_budget S) (p := lift q) (plane q) hy hz).1
  have hp := S.pos
  refine transfer Side.left S k lift ?_ ?_
    (bounded _ (by simp; positivity) (by simp; positivity)) ?_ h
  · intro x y a b e
    ext <;> simp only [coords,lift,Pair.x,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    linarith [congrArg (· * p.i) e]
  · rintro ⟨t,v⟩ ⟨ht,hv⟩
    change v = (Pair.hingeL ρ k A t).z at hv
    subst v
    let H := Pair.hingeL ρ k A t
    have hh : leftPlane k (2*ρ^20*k) (ρ^10) A H :=
      ((left_axis (M := 1/ρ^3) (Side.left.plate (scale S) hk hk').dpos.ne').mpr rfl).1
    have e : lift (t,H.z) = H := by
      have ex : p.x t H.z = H.x := by unfold Pair.x; rw [ei,eα,ek]; exact hh.symm
      change V.mk (p.x t H.z) t H.z = H
      rw [ex]
      rfl
    change coords (lift (t,H.z)) ∈ _
    rw [e]
    exact segment_mem Side.left S k ht
  · intro q hq
    obtain ⟨hy,hz,hl⟩ := core q hq
    apply bounded q hy
    have more : (1:ℝ)/ρ ≤ 7/ρ := by gcongr; norm_num
    unfold Pair.lower at hl
    refine abs_le.mpr ⟨?_,hz⟩
    linarith only [hl,abs_le.mp D₀.h,
      abs_le.mp (D₀.tangent D₀.l D₀.j (hy.trans more)),
      D₀.penalty p.B (q.1-p.j),D₀.drop 18 6,D₀.drop 44 6,pow_pos hp 6]

theorem right_hull (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ 1/ρ)
    (D₀ : p.Design ρ) (ei : p.j = k) (ek : p.l = 2*ρ^20*k)
    (eα : p.β = alpha p.l (ρ^10) ((Side.right.mount (scale S)).A k))
    {G : Set (ℝ × ℝ)}
    (core : ∀ x ∈ G, |x.1| ≤ 1/ρ ∧ -(ρ^6) ≤ x.2 ∧ x.2 ≤ p.upper x.1)
    {y z : ℝ} (h : (y,z) ∈ convexHull ℝ
      (Pair.segmentR ρ k ((Side.right.mount (scale S)).A k) ∪ G)) :
    Side.right.Panel (scale S) k ⟨y,p.v y z,z⟩ := by
  let A := (Side.right.mount (scale S)).A k
  let lift : ℝ × ℝ → V := fun q => ⟨q.1,p.v q.1 q.2,q.2⟩
  have plane (q : ℝ × ℝ) : rightPlane k (2*ρ^20*k) (ρ^10) A (lift q) := by
    simp only [rightPlane,lift,Pair.v,ei,eα,ek,A]
  have bounded (q : ℝ × ℝ) (hy : |q.1| ≤ 1/ρ) (hz : |q.2| ≤ ρ^6) :
      Side.right.Core (scale S) k (lift q) :=
    (Side.right.core_input (scale S) hk hk' (core_budget S) (p := lift q) (plane q) hy hz).1
  have hp := S.pos
  refine transfer Side.right S k lift ?_ ?_
    (bounded _ (by simp; positivity) (by simp; positivity)) ?_ h
  · intro x y a b e
    ext <;> simp only [coords,lift,Pair.v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    linarith [congrArg (· * p.j) e]
  · rintro ⟨t,v⟩ ⟨ht,hv⟩
    change v = (Pair.hingeR ρ k A t).z at hv
    subst v
    let H := Pair.hingeR ρ k A t
    have hh : rightPlane k (2*ρ^20*k) (ρ^10) A H :=
      ((right_axis (M := 1/ρ^3) (Side.right.plate (scale S) hk hk').dpos.ne').mpr rfl).1
    have e : lift (t,H.z) = H := by
      have ex : p.v t H.z = H.y := by unfold Pair.v; rw [ei,eα,ek]; exact hh.symm
      change V.mk t (p.v t H.z) H.z = H
      rw [ex]
      rfl
    change coords (lift (t,H.z)) ∈ _
    rw [e]
    exact segment_mem Side.right S k ht
  · intro q hq
    obtain ⟨hy,hz,hl⟩ := core q hq
    apply bounded q hy
    have more : (1:ℝ)/ρ ≤ 7/ρ := by gcongr; norm_num
    unfold Pair.upper at hl
    refine abs_le.mpr ⟨hz,?_⟩
    linarith only [hl,abs_le.mp D₀.h,
      abs_le.mp (D₀.tangent D₀.k D₀.i (hy.trans more)),
      D₀.penalty p.A (q.1-p.i),D₀.drop 18 6,D₀.drop 44 6,pow_pos hp 6]

section Numbered

variable {E W : Type} [Fintype E] [Fintype W] (G : Network E W) (j₀ : W) (l : L E) (j : R W)

theorem paper_slope (E W : Type) [Fintype E] [Fintype W] (d : Side) (i : ℕ) :
    (d.mount (powers (size_bounds E W).1)).A i =
    (d.mount (scale (paper E W).small)).A i := by
  change _ = slopes (1/(1/size E W)) (1/(1/size E W)^40)
    (fun k => chartI (2*(1/size E W)^20) (d.base (1/(1/size E W)^3)) ((1/size E W)^10) k) i
  simp only [Side.mount,chain,div_eq_mul_inv,one_mul,inv_pow,inv_inv]

theorem paper_row (W : Type) [Fintype W] (l : L E) : (num l:ℝ) ≤ 1/(paper E W).r := by
  change (paper E W).row l ≤ _
  linarith [((paper E W).rows l).2,(paper E W).im]

theorem paper_col (E : Type) [Fintype E] (j : R W) : (num j:ℝ) ≤ 1/(paper E W).r := by
  change (paper E W).col j ≤ _
  linarith [((paper E W).cols j).2,(paper E W).jm]

theorem paper_left {y z : ℝ} (hl : (y,z) ∈ plateL (paper E W) G j₀ l) :
    let d := paper E W
    let p := (d.build G j₀).face l j
    Side.left.Panel (scale d.small) (num l) ⟨p.x y z,y,z⟩ := by
  intro d p
  have ha : d.A l = (Side.left.mount (scale d.small)).A (num l) :=
    paper_slope E W Side.left (num l)
  refine left_hull d.small (num_range l).1 (paper_row W l) ((d.valid G j₀).design l j)
    rfl rfl ?_ (G := coreL (d.build G j₀) l) ?_ ?_
  · rw [← ha]; rfl
  · rintro ⟨t,v⟩ ⟨h₀,h₁,hv,h⟩
    exact ⟨(abs_of_nonneg h₀).le.trans (h₁.trans d.jm),hv,h j⟩
  · rw [← ha]; exact fullL d G j₀ l hl

theorem paper_right {u w : ℝ} (hj : (u,w) ∈ plateR (paper E W) G j₀ j) :
    let d := paper E W
    let p := (d.build G j₀).face l j
    Side.right.Panel (scale d.small) (num j) ⟨u,p.v u w,w⟩ := by
  intro d p
  have hb : d.B j = (Side.right.mount (scale d.small)).A (num j) :=
    paper_slope E W Side.right (num j)
  refine right_hull d.small (num_range j).1 (paper_col E j) ((d.valid G j₀).design l j)
    rfl rfl ?_ (G := coreR (d.build G j₀) j) ?_ ?_
  · rw [← hb]; rfl
  · rintro ⟨t,v⟩ ⟨h₀,h₁,hv,h⟩
    exact ⟨(abs_of_nonneg h₀).le.trans (h₁.trans d.im),hv,h l⟩
  · rw [← hb]; exact fullR d G j₀ j hj

theorem paper_pair :
    let d := paper E W
    let b := G.rect j₀ l j
    (d.build G j₀).face l j =
      mountedPair (fstBand b) (sndBand b) b.isSome d.small (num l) (num j) := by
  intro d b
  have ha : d.A l = (Side.left.mount (scale d.small)).A (num l) :=
    paper_slope E W Side.left (num l)
  have hb : d.B j = (Side.right.mount (scale d.small)).A (num j) :=
    paper_slope E W Side.right (num j)
  unfold mountedPair
  rw [← ha,← hb]
  rfl

theorem paper_release {y z u w r : ℝ}
    (hl : (y,z) ∈ plateL (paper E W) G j₀ l) (hj : (u,w) ∈ plateR (paper E W) G j₀ j) :
    let d := paper E W
    let p := (d.build G j₀).face l j
    let σ := scale d.small
    let five := chart (1/d.r^3) (d.r^24) 5
    let P : V := ⟨p.x y z,y,z⟩
    let U : V := ⟨u,p.v u w,w⟩
    (five ≤ r → r ≤ Side.left.flat σ (num l) →
      let a := Side.left.rotate σ (num l) r P
      let b := Side.right.rotate σ (num j) five U
      ¬ (|a.x-b.x| ≤ d.r^47 ∧ |a.y-b.y| ≤ d.r^47 ∧ |a.z-b.z| ≤ d.r^47)) ∧
    (five ≤ r → r ≤ Side.right.flat σ (num j) →
      Side.left.rotate σ (num l) (Side.left.flat σ (num l)) P ≠
        Side.right.rotate σ (num j) r U) := by
  intro d p σ five P U
  have lp := paper_left G j₀ l j hl
  have rp := paper_right G j₀ l j hj
  have ext := (plate_extent d G j₀ l j hl hj).1
  have a := (num_range l).1
  have b := (num_range j).1
  have c := paper_row W l
  have e := paper_col E j
  constructor
  · intro h₁ h₂
    change Side.left.Panel σ (num l) ⟨p.x y z,y,z⟩ at lp
    change Side.right.Panel σ (num j) ⟨u,p.v u w,w⟩ at rp
    change p.Extents d.r y z u w at ext
    unfold P U
    have eq := paper_pair G j₀ l j
    dsimp only at eq
    change p = _ at eq
    rw [eq] at lp rp ext ⊢
    exact left_release _ _ _ d.small a b c e (rect_bands G j₀ l j).2.2 y z u w r
      (from_five d.small h₁) h₂ lp rp ext
  · intro h₁ h₂
    exact Side.right_release σ a c b e lp rp (from_five d.small h₁) h₂

end Numbered
end SaddleKin.Bridge

#print axioms SaddleKin.Bridge.paper_release
