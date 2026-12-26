import ShellTransfer

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {L : ι → Side} {μ u v p : ℝ} {i j k : ι}

structure Corners (L : ι → Side) (μ : ℝ) where
  left : ι → ι
  right : ι → ι
  l : ∀ i, Corner L μ i (left i)
  r : ∀ i, Corner L μ i (right i)
  distinct : ∀ i, left i ≠ right i

def Panel.corners (F : Panel L μ) : Corners L μ := by
  choose l r h using F.ends
  exact ⟨l,r,fun i => (h i).2.1.some,fun i => (h i).2.2.some,fun i => (h i).1⟩

namespace Corners

variable (A : Corners L μ) (F : Panel L μ)

def edge (i : ι) (u p : ℝ) : Point :=
  ((1-u)*(A.l i).X p+u*(A.r i).X p,(1-u)*(A.l i).Y p+u*(A.r i).Y p,p)

theorem edge_slack (i j : ι) (u p : ℝ) :
    (L j).slack (A.edge i u p).1 (A.edge i u p).2.1 p =
      (1-u)*(L j).slack ((A.l i).X p) ((A.l i).Y p) p +
        u*(L j).slack ((A.r i).X p) ((A.r i).Y p) p := by
  simp only [edge,Side.slack]
  ring

def rim (F : Panel L μ) : Rim L ι where
  edge := A.edge
  cont := by
    intro i
    unfold edge Corner.X Corner.Y
    fun_prop
  depth := by intros; rfl
  on := by
    intro i u p hu hp
    have h := (F.edge_exact (A.l i) (A.r i) (A.distinct i) hp
      (x := (A.edge i u p).1) (y := (A.edge i u p).2.1)).mpr ⟨u,hu,rfl,rfl⟩
    exact ⟨h.1,i,h.2⟩
  full := by
    rintro ⟨x,y,p⟩ ⟨h,i,he⟩
    obtain ⟨u,hu,hx,hy⟩ := (F.edge_exact (A.l i) (A.r i) (A.distinct i)
      (show p ∈ UnitRange from h.1) (x := x) (y := y)).mp ⟨h,he⟩
    exact ⟨i,u,hu,Prod.ext hx.symm (Prod.ext hy.symm rfl)⟩

include F in
theorem edge_on (i : ι) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    OnSide L i (A.edge i u p).1 (A.edge i u p).2.1 p :=
  (F.edge_exact (A.l i) (A.r i) (A.distinct i) hp).mpr ⟨u,hu,rfl,rfl⟩

include F in
theorem edge_inj (i : ι) (hp : p ∈ UnitRange)
    (h : A.edge i u p = A.edge i v p) : u = v := by
  have h1 := (F.transported (A.l i) hp).2.1
  have h2 := (F.transported (A.r i) hp).2.2 (A.left i)
    (A.l i).different (A.distinct i).symm
  have h3 := A.edge_slack i (A.left i) u p
  rw [h,edge_slack,h1,mul_zero,mul_zero,zero_add,zero_add] at h3
  exact mul_right_cancel₀ (show (L (A.left i)).slack ((A.r i).X p) ((A.r i).Y p) p ≠ 0
    by linarith [F.small.1]) h3.symm

def endpoint (i j : ι) (u : ℝ) : Prop := (j = A.left i ∧ u = 0) ∨ (j = A.right i ∧ u = 1)

include F in
theorem edge_meets (hne : i ≠ j) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange)
    (h : (L j).slack (A.edge i u p).1 (A.edge i u p).2.1 p = 0) :
    A.endpoint i j u := by
  have hi := A.edge_on F i hu hp
  rcases F.side_contact (A.l i) (A.r i) (A.distinct i) hne hi ⟨hi.1,h⟩
    with ⟨hl,hx,hy⟩ | ⟨hr,hx,hy⟩
  · refine .inl ⟨hl,A.edge_inj F i hp ?_⟩
    apply Prod.ext
    · simpa [edge] using hx
    · apply Prod.ext
      · simpa [edge] using hy
      · rfl
  · refine .inr ⟨hr,A.edge_inj F i hp ?_⟩
    apply Prod.ext
    · simpa [edge] using hx
    · apply Prod.ext
      · simpa [edge] using hy
      · rfl

include F in
theorem edge_endpoint (h : A.endpoint i j u) (hp : p ∈ UnitRange) :
    (L i).det (L j) ≠ 0 ∧ (L j).slack (A.edge i u p).1 (A.edge i u p).2.1 p = 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨abs_pos.mp (F.small.1.trans_le (A.l i).angle),
      by simpa [edge] using (F.transported (A.l i) hp).2.1⟩
  · exact ⟨abs_pos.mp (F.small.1.trans_le (A.r i).angle),
      by simpa [edge] using (F.transported (A.r i) hp).2.1⟩

include F in
theorem edge_contacts (hu : u ∈ UnitRange) (hv : v ∈ UnitRange) (hp : p ∈ UnitRange) :
    A.edge i u p = A.edge j v p ↔
    (i = j ∧ u = v) ∨ (A.endpoint i j u ∧ A.endpoint j i v) := by
  have hi := (A.edge_on F i hu hp).2
  have hj := (A.edge_on F j hv hp).2
  constructor
  · intro h
    by_cases he : i = j
    · subst j; exact .inl ⟨rfl,A.edge_inj F i hp h⟩
    rw [h] at hi
    rw [← h] at hj
    exact .inr ⟨A.edge_meets F he hu hp hj,A.edge_meets F (Ne.symm he) hv hp hi⟩
  · rintro (⟨rfl,rfl⟩|⟨h1,h2⟩)
    · rfl
    obtain ⟨hd,he⟩ := A.edge_endpoint F h1 hp
    have hf := (A.edge_endpoint F h2 hp).2
    obtain ⟨hx,hy⟩ := Side.unique hd (hi.trans hf.symm) (he.trans hj.symm)
    exact Prod.ext hx (Prod.ext hy rfl)

include F in
theorem midpoint_strict (hne : i ≠ j) (hp : p ∈ UnitRange) :
    0 < (L j).slack (A.edge i (1/2) p).1 (A.edge i (1/2) p).2.1 p := by
  have h : (1/2:ℝ) ∈ UnitRange := ⟨by norm_num,by norm_num⟩
  refine lt_of_le_of_ne ((A.edge_on F i h hp).1.2 j) ?_
  intro he
  rcases A.edge_meets F hne h hp he.symm with ⟨_,e⟩|⟨_,e⟩ <;> norm_num at e

def frame (F : Panel L μ) (i : ι)
    (hn : ∀ x y, (∀ j, (L j).a*x+(L j).b*y ≤ 0) → x = 0 ∧ y = 0) : Frame L where
  X p := ((A.edge i (1/2) p).1 + (A.edge (A.left i) (1/2) p).1)/2
  Y p := ((A.edge i (1/2) p).2.1 + (A.edge (A.left i) (1/2) p).2.1)/2
  cx := by unfold edge Corner.X; simp only; fun_prop
  cy := by unfold edge Corner.Y; simp only; fun_prop
  bounded := hn
  inside := by
    intro j p hp
    have hh : (1/2:ℝ) ∈ UnitRange := ⟨by norm_num,by norm_num⟩
    have hi : 0 ≤ (L j).slack (A.edge i (1/2) p).1 (A.edge i (1/2) p).2.1 p :=
      (A.edge_on F i hh hp).1.2 j
    have hj : 0 ≤ (L j).slack (A.edge (A.left i) (1/2) p).1
      (A.edge (A.left i) (1/2) p).2.1 p := (A.edge_on F (A.left i) hh hp).1.2 j
    by_cases he : i = j
    · subst j
      have hpos := A.midpoint_strict F (A.l i).different.symm hp
      unfold Side.slack at hi hpos ⊢
      linarith
    · have hpos := A.midpoint_strict F he hp
      unfold Side.slack at hj hpos ⊢
      linarith

end Corners
end
end SaddleShell
