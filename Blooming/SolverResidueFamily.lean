import SolverResidue

namespace Bridge.Workspace
open Complexity Finset

def ResidueFamily {X : Type} (s : X → Word) (f : X → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u j → Residues u (fun y => f (x y) (j y))

namespace ResidueFamily
variable {X : Type} {s : X → Word} {f : X → ℕ → ℤ} {n : X → ℕ}

theorem sum (h : ResidueFamily s f) (hn : Short s n) :
    Residues s (fun x => ∑ j ∈ range (n x), f x j) := by
  intro Y u x m hx hm hp
  apply (hn.lift x hx).boundedFold hm
    (v:=fun y k => reduced (∑ j ∈ range k, f (x y) j) (m y))
    (fun y k a => (a + reduced (f (x y) k) (m y)) % m y)
  · exact (Short.const u 0).change fun _ => by simp [reduced]
  · intro Z t y k a hy hk ha
    have d := hm.lift y hy
    have term := (h (x ∘ y) (hx.lift y hy) hk) id (Space.id t) d (fun z => hp (y z))
    exact (ha.add term).rem d
  · intro y k
    rw [sum_range_succ,reduced_add _ _ (hp y)]
  · exact fun y _ _ => (reduced_lt _ (hp y)).le

theorem prod (h : ResidueFamily s f) (hn : Short s n) :
    Residues s (fun x => ∏ j ∈ range (n x), f x j) := by
  intro Y u x m hx hm hp
  apply (hn.lift x hx).boundedFold hm
    (v:=fun y k => reduced (∏ j ∈ range k, f (x y) j) (m y))
    (fun y k a => (a * reduced (f (x y) k) (m y)) % m y)
  · exact ((Residues.const u 1) id (Space.id u) hm hp).change fun _ => by simp
  · intro Z t y k a hy hk ha
    have d := hm.lift y hy
    have term := (h (x ∘ y) (hx.lift y hy) hk) id (Space.id t) d (fun z => hp (y z))
    exact (ha.mul term).rem d
  · intro y k
    rw [prod_range_succ,reduced_mul _ _ (hp y)]
  · exact fun y _ _ => (reduced_lt _ (hp y)).le

#print axioms sum
#print axioms prod
end ResidueFamily
end Bridge.Workspace
