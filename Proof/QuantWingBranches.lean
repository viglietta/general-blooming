import QuantWingTime

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform

variable {α : Type} {e B p k K H : ℕ} {f : α → R} {g : α → V}
  {s : Boundary} {w : Window α} {ws : List (Window α)}

def Ready (s : Boundary) (g : α → V) (f : α → R) (B p H : ℕ) (a b c d : α) :=
  s.Valid ∧ (Quad.lifted s).within (EffectivePlane.step (stableBits B p))
    (Tagged.quad (lift ∘ g) a b c d) ∧
    ∀ t : Tagged α, Four.distinct (a,b,c,d) → Branch f H a b c d t →
      Realizes s (EffectivePlane.step (stableBits B p)) (stableAllowance B p H)
        (t.read (lift ∘ g)) (instructions g (stableAllowance B p H) t a b c d)

theorem ready {a b c d : α} (r : Robust e B p f g)
    (v : Acc (stableAllowance B p H) s (Tagged.quad (lift ∘ g) a b c d)) :
    Ready s g f B p H a b c d := by
  obtain ⟨a₁,a₂⟩ := stable_start v
  exact ⟨a₁,a₂,fun _ hd ⟨ht,ha,hb,hc,he,dep⟩ => realize_stable r hd ht ha hb hc he dep v⟩

theorem completed_at {u : Window α} {l r : List (Window α)}
    (h : Finished g K k s (l++u::r)) : Completed u g K k (fold g K s l) := by
  induction l generalizing s with
  | nil => exact (show Completed u g K k s ∧ _ from h).1
  | cons x l ih =>
    rw [List.cons_append,Finished] at h
    exact ih h.2

def available (w : Window α) (g : α → V) (f : α → R) (B p H : ℕ) (off along : Boundary) :=
  Ready off g f B p H w.b w.x w.f w.y ∧ Ready along g f B p H w.x w.a w.y w.d

def precision (B p H n : ℕ) := launchBits (stableAllowance B p H) B p n

theorem attach_branches (z : Robust e B p f g) (j : Indexed (w::ws))
    (a : Acc (precision B p H ws.length) s (w.starting g))
    (n : precision B p H ws.length ≤ K) :
    available w g f B p H (w.headBranch g K s) (w.launch g K s) ∧
    ∀ (l : List (Window α)) (u : Window α) (r : List (Window α)), ws = l++u::r →
      let v := fold g K (w.launch g K s) l
      available u g f B p H (u.branch g K v) (u.exit g K v) := by
  obtain ⟨head,tail⟩ := initialize_all (k:=stableAllowance B p H) z j a n
  refine ⟨⟨ready z head.off,ready z head.along⟩,?_⟩
  intro l u r eq
  rw [eq] at tail
  have h := completed_at tail
  exact ⟨ready z h.off,ready z h.along⟩

theorem fixed_chain (z : Robust e B p f g) (j : Indexed (w::ws)) (H : ℕ) :
    let M := precision B p H ws.length
    let s := firstBoundary (g w.a) (g w.b) (g w.d) (g w.f) (initialBits M B p)
    Four.distinct (w.a,w.b,w.d,w.f) →
      available w g f B p H (w.headBranch g M s) (w.launch g M s) ∧
      ∀ (l : List (Window α)) (u : Window α) (r : List (Window α)), ws = l++u::r →
        let v := fold g M (w.launch g M s) l
        available u g f B p H (u.branch g M v) (u.exit g M v) := by
  intro M s h
  exact attach_branches z j (firstBoundary_estimate z h M) le_rfl

#print axioms attach_branches
#print axioms fixed_chain
end SaddleMount.TrianglePair.Wing
