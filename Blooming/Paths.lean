import Logic

namespace FreeNet
noncomputable section
abbrev Board (E V : Type) := (E → ℝ) × (V → ℝ)

namespace Network
variable {E V : Type} (G : Network E V)

def posed (a : E → Bool) : Board E V := (enc a, G.selectors a)

def core : Set (Board E V) := {p |
  (∀ i, |p.1 i| ≤ 2) ∧ ∀ j, |p.2 j| ≤ 2 ∧
    (G.gate j).tests (fun i => G.score p.1 j i = 2) (1/2) (p.2 j)}

def ready (a : E → Bool) (z : V → ℝ) :=
  ∀ j, |z j| ≤ 2 ∧ (G.gate j).tests (G.inward a j) (1/2) (z j)

theorem initial {a : E → Bool} (h : G.legal a) : G.ready a (G.selectors a) :=
  fun j => Gate.parked (h j)

theorem ready_core {a : E → Bool} {z : V → ℝ} (h : G.ready a z) :
    (enc a, z) ∈ G.core :=
  ⟨enc_bound a, fun j => ⟨(h j).1, Gate.mono (h j).2 (fun _ hi => G.score_enc hi)⟩⟩

theorem slide_path (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a)
    {x y : V → ℝ} (hx : G.ready a x) (hy : G.ready a y) :
    JoinedIn G.core (enc a, x) (enc a, y) := by
  apply JoinedIn.ofLine (f := fun t : ℝ => (enc a, fun j => mix (x j) (y j) t))
  · unfold mix
    fun_prop
  · simp [mix]
  · simp [mix]
  rintro _ ⟨t,ht,rfl⟩
  apply G.ready_core
  intro j
  exact ⟨mix_bound ht (hx j).1 (hy j).1,
    Gate.slide (hp a ha j) (hx j).2 (hy j).2 (between ht _ _)⟩

theorem flip_path (hp : G.protectedOR) {a b : E → Bool} (h : Flip G.legal a b) :
    JoinedIn G.core (G.posed a) (G.posed b) := by
  let F := fun j i => G.inward a j i ∧ G.inward b j i
  let z := fun j => (G.gate j).park (F j)
  have mid : ∀ j, |z j| ≤ 2 ∧ (G.gate j).tests (F j) (1/2) (z j) :=
    fun j => Gate.parked (G.common h j)
  have left : G.ready a z := fun j => ⟨(mid j).1, Gate.mono (mid j).2 (fun _ p => p.1)⟩
  have right : G.ready b z := fun j => ⟨(mid j).1, Gate.mono (mid j).2 (fun _ p => p.2)⟩
  refine (G.slide_path hp h.1 (G.initial h.1) left).trans (JoinedIn.trans ?_
    (G.slide_path hp h.2.1 right (G.initial h.2.1)))
  apply JoinedIn.ofLine (f := fun t : ℝ => ((fun i => mix (enc a i) (enc b i) t), z))
  · unfold mix
    fun_prop
  · simp [mix]
  · simp [mix]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨fun i => mix_bound ht (enc_bound a i) (enc_bound b i), fun j =>
    ⟨(mid j).1, Gate.mono (mid j).2 ?_⟩⟩
  intro i hi
  have eq : a i = b i := hi.1.trans hi.2.symm
  have same : enc b i = enc a i := by simp [enc, eq]
  have fixed : mix (enc a i) (enc b i) t = enc a i := by rw [same]; unfold mix; ring
  simpa only [score, fixed] using G.score_enc hi.1

theorem lift_path (hp : G.protectedOR) {a b : E → Bool} (ha : G.legal a)
    (h : Relation.ReflTransGen (Flip G.legal) a b) :
    JoinedIn G.core (G.posed a) (G.posed b) := by
  induction h with
  | refl => exact JoinedIn.refl (G.ready_core (G.initial ha))
  | tail _ e ih => exact ih.trans (G.flip_path hp e)

end Network
end
end FreeNet
