import ShellFull

namespace SaddleShell
noncomputable section
open Set Relation

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {i : ι} {m n : Option ι} {P Q : Point}

namespace Cuts
abbrev Id (F : Family H μ) := Σ m, Label F m

def rootId : Id F := ⟨none,.front⟩

def depth : Id F → ℕ
  | ⟨none,.front⟩ => 0
  | ⟨some _,.front⟩ => 1
  | ⟨none,.rear⟩ => 2
  | ⟨some _,.rear⟩ => 3
  | ⟨none,.side _ _⟩ => 1
  | ⟨some _,.side _ _⟩ => 2

variable (C : Cuts F)

def parent : Id F → Id F
  | ⟨_,.front⟩ => rootId
  | ⟨none,.rear⟩ => ⟨none,.side C.bridge C.legal⟩
  | ⟨some _,.rear⟩ => ⟨none,.rear⟩
  | ⟨m,.side _ _⟩ => ⟨m,.front⟩

def Adjacent (a b : Id F) : Prop :=
  (a ≠ rootId ∧ parent C a = b) ∨ (b ≠ rootId ∧ parent C b = a)

theorem depth_bound (a : Id F) : depth a ≤ 3 := by
  rcases a with ⟨_|i,l⟩ <;> cases l <;> simp [depth]

theorem parent_depth {a : Id F} (ha : a ≠ rootId) :
    depth a = depth (parent C a)+1 := by
  rcases a with ⟨_|i,l⟩ <;> cases l <;> first | rfl | exact (ha rfl).elim

theorem height_three (a : Id F) :
    parent C (parent C (parent C a)) = rootId := by
  rcases a with ⟨_|i,l⟩ <;> cases l <;> rfl

theorem adj_iff {a b : Id F} :
    Adjacent C a b ↔
    (depth a = depth b+1 ∧ parent C a = b) ∨
    (depth b = depth a+1 ∧ parent C b = a) := by
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact .inl ⟨parent_depth C h,rfl⟩
    · exact .inr ⟨parent_depth C h,rfl⟩
  · rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact .inl ⟨by rintro rfl; simp [depth,rootId] at h,h'⟩
    · exact .inr ⟨by rintro rfl; simp [depth,rootId] at h,h'⟩

theorem rooted (a : Id F) :
    Relation.ReflTransGen (Adjacent C) a rootId := by
  have step : ∀ b : Id F, Relation.ReflTransGen (Adjacent C) b (parent C b) := by
    intro b
    by_cases h : b = rootId
    · subst b
      exact .refl
    exact .single (.inl ⟨h,rfl⟩)
  have h := (step a).trans ((step _).trans (step _))
  rw [height_three] at h
  exact h

theorem connected (a b : Id F) : Relation.ReflTransGen (Adjacent C) a b := by
  have rev : ∀ {x y : Id F}, Relation.ReflTransGen (Adjacent C) x y →
      Relation.ReflTransGen (Adjacent C) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ g ih => exact .head (Or.symm g) ih
  exact (rooted C a).trans (rev (rooted C b))

theorem acyclic (f : ℕ → Id F) (h : ∀ n, Adjacent C (f n) (f (n+1))) :
    ∃ n, f n = f (n+2) := by
  have hdown : ∀ n, depth (f n) < depth (f (n+1)) ∨
      depth (f n) = depth (f (n+1))+1 := by
    intro n
    rcases (adj_iff C).mp (h n) with h1|h1
    · exact .inr h1.1
    · exact .inl (by omega)
  have hup : ∃ n, depth (f n) < depth (f (n+1)) := by
    have hb := depth_bound (f 0)
    by_contra! he
    have h1 := hdown 0
    have h2 := hdown 1
    have h3 := hdown 2
    have h4 := hdown 3
    have g1 := he 0
    have g2 := he 1
    have g3 := he 2
    have g4 := he 3
    norm_num at h1 h2 h3 h4 g1 g2 g3 g4
    omega
  obtain ⟨k,hk⟩ := hup
  by_contra! hn
  have more : ∀ n, depth (f n) < depth (f (n+1)) →
      depth (f (n+1)) < depth (f (n+2)) := by
    intro n hs
    have eq : parent C (f (n+1)) = f n := by
      rcases (adj_iff C).mp (h n) with g|g
      · omega
      · exact g.2
    rcases (adj_iff C).mp (h (n+1)) with g|g
    · exact False.elim (hn n (eq.symm.trans g.2))
    · rw [show n+1+1 = n+2 by omega] at g
      omega
  have h1 := more k hk
  have h2 := more (k+1) h1
  have h3 := more (k+2) h2
  have hb := depth_bound (f (k+4))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3
  omega

def Lies (R : Point) (d : Id F) : Prop :=
  ∃ a : C.Mark d.1, a.on d.2 ∧ (F.panel d.1).physical a.pos = R

def HingeAt (R : Point) (a b : Id F) :=
  C.Adjacent a b ∧ C.Lies R a ∧ C.Lies R b

def SameCopy (R : Point) := ReflTransGen (C.HingeAt R)

theorem same_symm {R : Point} {a b : Id F} (h : C.SameCopy R a b) :
    C.SameCopy R b a := by
  induction h with
  | refl => exact .refl
  | tail _ g ih => exact .head ⟨Or.symm g.1,g.2.2,g.2.1⟩ ih

theorem identified {R : Point} {a b : Id F} (ha : C.Lies R a) (hb : C.Lies R b)
    (h : a ≠ rootId) (he : C.parent a = b) : C.SameCopy R a b :=
  .single ⟨.inl ⟨h,he⟩,ha,hb⟩

theorem side_mark (j : Fin ((F.panel m).n+1)) (hj : ¬ F.joinedSide m j)
    (h : OnSide (F.panel m).K j P.1 P.2.1 P.2.2) :
    ∃ a : C.Mark m, a.on (.side j hj) ∧ a.pos = P := by
  have hp : P ∈ F.outside m := ⟨h.1,.inr (.inr ⟨j,hj,h.2⟩)⟩
  by_cases he : C.fixed m = some j
  · exact ⟨⟨P,none,hp,.inr ⟨j,he,h⟩⟩,⟨h,.inl ⟨he,rfl⟩⟩,rfl⟩
  · exact ⟨⟨P,some j,hp,⟨h,C.outward _ _ hj,he⟩⟩,⟨h,.inr ⟨he,rfl⟩⟩,rfl⟩

theorem front_mark (hp : P ∈ cell (F.panel m).K) (hz : P.2.2 = 0) :
    ∃ a : C.Mark m, a.on .front ∧ a.pos = P :=
  ⟨⟨P,none,⟨hp,.inl hz⟩,.inl ⟨hp,.inl hz⟩⟩,⟨rfl,hz⟩,rfl⟩

theorem rear_mark (hp : P ∈ cell (F.panel m).K) (hz : P.2.2 = 1) :
    ∃ a : C.Mark m, a.on .rear ∧ a.pos = P :=
  ⟨⟨P,none,⟨hp,.inr (.inl hz)⟩,.inl ⟨hp,.inr hz⟩⟩,⟨rfl,hz⟩,rfl⟩

theorem all_points : F.skin = {R | ∃ l, C.Lies R l} := by
  ext R
  constructor
  · intro h
    obtain ⟨m,P,hp,rfl⟩ := mem_iUnion.mp h
    obtain ⟨a,rfl⟩ := C.has_mark hp
    obtain ⟨l,hl⟩ := a.label
    exact ⟨⟨m,l⟩,a,hl,rfl⟩
  · rintro ⟨⟨m,l⟩,a,_,rfl⟩
    exact mem_iUnion.mpr ⟨m,a.pos,a.exterior,rfl⟩

end Cuts
end
end SaddleShell
