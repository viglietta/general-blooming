import RadicalField

noncomputable section
namespace PairedInteger.Radical
open Complexity ConvexUnfolding FreeNet.BitGrid
open scoped Classical
variable {X : Type} {s : X → Word} {f g : X → ℝ}

def Tower (s : X → Word) (f : X → ℝ) :=
  ∀ F : Field s, ∃ G : Field s, (∀ x, F.mem x → G.mem x) ∧ G.mem f

namespace Tower

theorem start (e : Rational s f) : Tower s f :=
  fun F => ⟨F,fun _ => id,F.rational e⟩

theorem computed {x : X → ℚ} (u : Q s x) : Tower s (fun i => (x i:ℝ)) :=
  start ⟨_,Tally.length u,fun _ => q_height le_rfl⟩

theorem zero (s : X → Word) : Tower s (fun _ => 0) := fun F => ⟨F,fun _ => id,F.zero⟩

theorem one (s : X → Word) : Tower s (fun _ => 1) := fun F => ⟨F,fun _ => id,F.one⟩

theorem both (u : Tower s f) (v : Tower s g) (F : Field s) :
    ∃ G : Field s, (∀ x, F.mem x → G.mem x) ∧ G.mem f ∧ G.mem g := by
  obtain ⟨U,l,h⟩ := u F
  obtain ⟨W,r,k⟩ := v U
  exact ⟨W,fun x e => r x (l x e),r _ h,k⟩

theorem add (u : Tower s f) (v : Tower s g) : Tower s (fun i => f i + g i) := by
  intro F
  obtain ⟨G,z,a,b⟩ := u.both v F
  exact ⟨G,z,G.add a b⟩

theorem sub (u : Tower s f) (v : Tower s g) : Tower s (fun i => f i - g i) := by
  intro F
  obtain ⟨G,z,a,b⟩ := u.both v F
  exact ⟨G,z,G.sub a b⟩

theorem mul (u : Tower s f) (v : Tower s g) : Tower s (fun i => f i * g i) := by
  intro F
  obtain ⟨G,z,a,b⟩ := u.both v F
  exact ⟨G,z,G.mul a b⟩

theorem cut (u : Tower s f) (v : Tower s g) (p : X → Prop) :
    Tower s (fun i => if p i then f i else g i) := by
  intro F
  obtain ⟨G,z,a,b⟩ := u.both v F
  exact ⟨G,z,G.cut p a b⟩

theorem inv (u : Tower s f) : Tower s (fun i => (f i)⁻¹) := by
  intro F
  obtain ⟨G,z,a⟩ := u F
  exact ⟨G,z,G.inv a⟩

theorem div (u : Tower s f) (v : Tower s g) : Tower s (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using u.mul v.inv

theorem sqrt (u : Tower s f) : Tower s (fun i => Real.sqrt (f i)) := by
  intro F
  obtain ⟨G,z,a⟩ := u F
  exact ⟨G.adjoin a,fun x e => G.old _ (z x e),G.generator f⟩

theorem bound (u : Tower s f) : Bounded s f := by
  obtain ⟨G,_,a⟩ := u (base s)
  exact G.bound a

theorem separated (u : Tower s f) :
    ∃ n : X → ℕ, Tally s n ∧ ∀ x, f x ≠ 0 → 1/2^(n x) ≤ |f x| := by
  obtain ⟨n,k,h⟩ := u.inv.bound
  refine ⟨n,k,fun i p => ?_⟩
  have v := h i
  rw [abs_inv] at v
  rw [one_div]
  exact (inv_le_comm₀ (by positivity) (abs_pos.mpr p)).mpr v

theorem lower (u : Tower s f) (p : ∀ i, 0 < f i) :
    ∃ n : X → ℕ, Tally s n ∧ ∀ x, 0 < (1:ℝ)/2^(n x) ∧ 1/2^(n x) ≤ f x := by
  obtain ⟨n,k,h⟩ := u.separated
  exact ⟨n,k,fun x => ⟨by positivity,by simpa only [abs_of_pos (p x)] using h x (p x).ne'⟩⟩

end Tower
#print axioms Tower.separated
#print axioms Tower.sqrt
end PairedInteger.Radical
end
