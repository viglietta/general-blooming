import GridIndexedCenters

noncomputable section
namespace SaddleMount.TrianglePair.Wing.Hub
open EffectivePlane ExplicitNormal Approx Approx.Grid Approx.Grid.Anchored TriangleTree.Deform
open PairedInteger.Anchored
variable {α : Type} [DecidableEq α]

def scale (h : Hub α) (g : α → V) := factor (g h.b) (g h.a) (g h.w) (g h.x)

def boost (h : Hub α) (g : α → V) := fun i => (h.scale g : ℝ) • lift (g i)

def grid (h : Hub α) (g : α → V) (r : α → ℕ) (e B N : ℕ) :=
  cloud B (0+e+1) (N.log2.succ+3) h.b h.a h.w h.x
    (h.boost g) (Approx.Grid.Anchored.index h.b h.a h.w h.x r)

theorem grid_ok {h : Hub α} {g : α → V} {r : α → ℕ} {B N : ℕ} (e : ℕ)
    (v : Four.distinct (h.b,h.a,h.w,h.x)) (t : Four.test (lift ∘ g) (h.b,h.a,h.w,h.x) ≠ 0)
    (inj : Function.Injective r) (lim : ∀ i, r i < N)
    (b : ∀ i, ‖h.boost g i‖ ≤ 2^B) :
    let z := h.grid g r e B N
    Robust e B (PairedInteger.Anchored.precision N e 0 B) (h.boost g) z ∧
      z h.a = (h.scale g:ℚ) • g h.a ∧ z h.b = (h.scale g:ℚ) • g h.b ∧
      z h.x = (h.scale g:ℚ) • g h.x ∧ z h.w = (h.scale g:ℚ) • g h.w := by
  have p := indexed v inj (fun i => rank_size (lim i))
  have fr := (frame_scale t).mono (show 0 ≤ 0+e+1 by omega)
  have u : Function.Injective lift := by
    intro x y eq
    simpa only [lift,Prod.ext_iff,Rat.cast_inj] using eq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := unchanged p B fr
  intro z
  refine ⟨precise p b fr (by omega),u ?_,u ?_,u ?_,u ?_⟩
  all_goals rw [scaled_lift]
  · exact h₂
  · exact h₁
  · exact h₄
  exact h₃
end SaddleMount.TrianglePair.Wing.Hub
end

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing (Hub)
open TriangleTree.Deform

open PairedInteger.Anchored
variable {B N e : ℕ} {g : Points I} {r : Site I → ℕ} {A H X Y U W : ℝ}

theorem chart_stance (a : Aligned I (lift ∘ g) A H X Y U W)
    {s c : ℚ} (hs : Real.sin (angle I) = s) (hc : Real.cos (angle I) = c)
    (unit : s^2+c^2=1) : Stance I g (vertical c s) (vertical 1 0) := by
  have low := a.low
  have high := a.high
  have west := a.west
  have east := a.east
  rw [hc,hs] at west
  have axis (p : V) (x : ℝ) (e : lift p = (x,0,0)) : p = TrianglePair.start p.1 := by
    simp only [lift,Prod.mk.injEq,Rat.cast_eq_zero] at e
    exact Prod.ext rfl (Prod.ext e.2.1 e.2.2)
  have tilt : g (false,westID I) = inPage c s (g (false,westID I)).1
      (c*(g (false,westID I)).2.1 + s*(g (false,westID I)).2.2) := by
    simp only [Function.comp_apply,lift,Prod.mk.injEq] at west
    let t := g (false,westID I)
    have e : ((c*t.2.1+s*t.2.2:ℚ):ℝ) = Y := by
      have u : (s:ℝ)^2+(c:ℝ)^2=1 := by exact_mod_cast unit
      simp only [t,Rat.cast_add,Rat.cast_mul,west.2.1,west.2.2]
      linear_combination Y*u
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply Rat.cast_injective (α:=ℝ)
      simp only [inPage,Rat.cast_mul,west.2.1,west.2.2]
      simpa only [t,Rat.cast_add,Rat.cast_mul,west.2.1,west.2.2] using congrArg ((c:ℝ) * ·) e.symm
    apply Rat.cast_injective (α:=ℝ)
    simp only [inPage,Rat.cast_mul,west.2.1,west.2.2]
    simpa only [t,Rat.cast_add,Rat.cast_mul,west.2.1,west.2.2] using congrArg ((s:ℝ) * ·) e.symm
  have flat : g (false,eastID I) = inPage 1 0 (g (false,eastID I)).1 (g (false,eastID I)).2.1 := by
    simp only [Function.comp_apply,lift,Prod.mk.injEq,Rat.cast_eq_zero] at east
    simp [Prod.ext_iff,inPage,east.2.2]
  constructor
  · simp only [hub]
    rw [axis _ _ low,axis _ _ high,tilt]
    exact hub_face unit _ _ _ _
  simp only [hub]
  rw [axis _ _ low,axis _ _ high,flat]
  exact hub_face (by norm_num) _ _ _ _

theorem face_scaled {a b x n : V} (v : TrianglePair.Face a b x n) (z : ℚ) :
    TrianglePair.Face (z • a) (z • b) (z • x) n := by
  obtain ⟨⟨u,t⟩,_,w⟩ := v
  exact ⟨⟨u,by rw [dot_scale,dot_scale,t]⟩,⟨u,by rw [dot_scale,dot_scale,w]⟩⟩

theorem indexed_grid (a : Aligned I (lift ∘ g) A H X Y U W)
    (ord : A < H) (yn : Y ≠ 0) (wn : W ≠ 0)
    (inj : Function.Injective r) (lim : ∀ i, r i < N)
    (b : ∀ i, ‖(hub I).boost g i‖ ≤ 2^B) (e : ℕ) :
    let t := hub I
    let z := t.grid g r e B N
    Grid.Robust e B (precision N e 0 B) (t.boost g) z ∧
      (∀ s c : ℚ, Real.sin (angle I) = s → Real.cos (angle I) = c → s^2+c^2=1 →
         Stance I z (vertical c s) (vertical 1 0)) ∧
      ∀ x, marked I x → z (false,x) = (t.scale g:ℚ) • g (false,x) := by
  have h : Four.distinct ((hub I).b,(hub I).a,(hub I).w,(hub I).x) := four I
  have t : Four.test (lift ∘ g) ((hub I).b,(hub I).a,(hub I).w,(hub I).x) ≠ 0 :=
    aligned_marks I a ord yn wn
  obtain ⟨v,l,j,x,w⟩ := Hub.grid_ok (h:=hub I) e h t inj lim b
  refine ⟨v,?_,?_⟩
  · intro s c hs hc unit
    have u := chart_stance I a hs hc unit
    constructor
    · rw [l,j,x]
      exact face_scaled u.west _
    rw [l,j,w]
    exact face_scaled u.east _
  rintro i ⟨(_|_),q⟩
  · rw [left_labels] at q
    rcases q with rfl|rfl|rfl
    · exact l
    · exact j
    exact x
  rw [right_labels] at q
  rcases q with rfl|rfl|rfl
  · exact l
  · exact j
  exact w

#print axioms indexed_grid
end TriangleTree.Book.Jacket.Repaired
end
