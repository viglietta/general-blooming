import ShellEdges

namespace SaddleShell

inductive Face (L R U : Type*) where
  | front
  | leaf (l : L)
  | bridge
  | rear
  | copy (l : L)
  | rootStrip (i : R)
  | leafStrip (i : U)

namespace Face
variable {L R U : Type*} (owner : U → L)

def depth : Face L R U → ℕ
  | front => 0
  | leaf _ | bridge | rootStrip _ => 1
  | rear | leafStrip _ => 2
  | copy _ => 3

def parent : Face L R U → Face L R U
  | front | leaf _ | bridge | rootStrip _ => front
  | rear => bridge
  | copy _ => rear
  | leafStrip i => leaf (owner i)

def Adj (a b : Face L R U) : Prop :=
  (a ≠ front ∧ parent owner a = b) ∨ (b ≠ front ∧ parent owner b = a)

theorem depth_bound (a : Face L R U) : depth a ≤ 3 := by
  cases a <;> simp [depth]

theorem parent_depth {a : Face L R U} (ha : a ≠ front) :
    depth a = depth (parent owner a)+1 := by
  cases a <;> first | rfl | contradiction

theorem height_three (a : Face L R U) :
    parent owner (parent owner (parent owner a)) = front := by
  cases a <;> rfl

theorem adj_iff {a b : Face L R U} :
    Adj owner a b ↔
    (depth a = depth b+1 ∧ parent owner a = b) ∨
    (depth b = depth a+1 ∧ parent owner b = a) := by
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact .inl ⟨parent_depth owner h,rfl⟩
    · exact .inr ⟨parent_depth owner h,rfl⟩
  · rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact .inl ⟨by rintro rfl; simp [depth] at h,h'⟩
    · exact .inr ⟨by rintro rfl; simp [depth] at h,h'⟩

theorem rooted (a : Face L R U) :
    Relation.ReflTransGen (Adj owner) a front := by
  have step : ∀ b : Face L R U, Relation.ReflTransGen (Adj owner) b (parent owner b) := by
    intro b
    by_cases h : b = front
    · subst b
      exact .refl
    exact .single (.inl ⟨h,rfl⟩)
  have h := (step a).trans ((step _).trans (step _))
  rw [height_three] at h
  exact h

theorem connected (a b : Face L R U) : Relation.ReflTransGen (Adj owner) a b := by
  have rev : ∀ {x y : Face L R U}, Relation.ReflTransGen (Adj owner) x y →
      Relation.ReflTransGen (Adj owner) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ g ih => exact .head (Or.symm g) ih
  exact (rooted owner a).trans (rev (rooted owner b))

theorem acyclic (f : ℕ → Face L R U) (h : ∀ n, Adj owner (f n) (f (n+1))) :
    ∃ n, f n = f (n+2) := by
  have hdown : ∀ n, depth (f n) < depth (f (n+1)) ∨
      depth (f n) = depth (f (n+1))+1 := by
    intro n
    rcases (adj_iff owner).mp (h n) with h1|h1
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
    have eq : parent owner (f (n+1)) = f n := by
      rcases (adj_iff owner).mp (h n) with g|g
      · omega
      · exact g.2
    rcases (adj_iff owner).mp (h (n+1)) with g|g
    · exact False.elim (hn n (eq.symm.trans g.2))
    · rw [show n+1+1 = n+2 by omega] at g
      omega
  have h1 := more k hk
  have h2 := more (k+1) h1
  have h3 := more (k+2) h2
  have hb := depth_bound (f (k+4))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3
  omega

end Face
end SaddleShell
