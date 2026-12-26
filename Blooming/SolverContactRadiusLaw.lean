import SolverContactRadiusBox
import SolverContactRadiusSlack
import SolverSectionBoundary

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity LeanCanny.ETR Bridge.Workspace Set Filter Topology
open BoxSyntax (Spec params DataP)
open Bridge.Emit (ones)
noncomputable section

variable {l M h : ℕ} {T : ℝ → ℝ → Set (Fin l → ℝ)} {v : (Fin l → ℝ) → ℝ}

def Law (T : ℝ → ℝ → Set (Fin l → ℝ)) (v : (Fin l → ℝ) → ℝ) (M h : ℕ) : Prop :=
  ∃ q : Table, Active M M M q ∧ Height M M M (2^h) q ∧
    ∀ t u, ∀ p ∈ T t u, (∀ᶠ z in 𝓝[T t u] p, v p ≤ v z) →
      equation M M M (realTable q) t u (v p) = 0

def Family (l : ℕ) (f g : Term)
    (F : ℝ → ℝ → (Fin l → ℝ) → ℝ) (v : (Fin l → ℝ) → ℝ) :=
  Spec l 0 2 f g (fun p z _ => F (p ⟨l+2,by unfold params; omega⟩)
    (p ⟨l+3,by unfold params; omega⟩) z) v

theorem Family.feasible {f g : Term} {F : ℝ → ℝ → (Fin l → ℝ) → ℝ}
    (ok : Family l f g F v) (mem : ∀ t u z, z ∈ T t u ↔ F t u z = 0) :
    Boundary.feasible (BoxSyntax.cost l 0 2 f g) = region T v := by
  have eq : T = fun t u => {z | ∃ _a : Fin 0 → ℝ, F t u z = 0} := by
    funext t u
    ext z
    simp [mem]
  rw [eq]
  unfold Family at ok
  exact Set.ext fun p => ok.feasible_iff p

theorem from_boundary {c : ℕ → ℤ} (van : BoxBoundary.Vanishes (region T v) M c)
    (nz : ∃ i < (M+1)^(l+4), c i ≠ 0)
    (bd : ∀ i < (M+1)^(l+4), (c i).natAbs < 2^h) :
    Law T v M h := by
  obtain ⟨a,ha,live⟩ := packet_nonzero nz
  exact ⟨_,live,packet_height ha bd,
    fun _ _ _ hp low => local_equation van hp low ha⟩

theorem effective {X : Type} {s : X → Word} {n : X → ℕ} {f g : X → Term}
    {F : ∀ x, ℝ → ℝ → (Fin (n x) → ℝ) → ℝ}
    {v : ∀ x, (Fin (n x) → ℝ) → ℝ}
    {T : ∀ x, ℝ → ℝ → Set (Fin (n x) → ℝ)}
    (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (hg : Space s (fun x => (g x).toData.toBits))
    (spec : ∀ x, Family (n x) (f x) (g x) (F x) (v x))
    (mem : ∀ x t u z, z ∈ T x t u ↔ F x t u z = 0) :
    ∃ M h : X → ℕ, Short s M ∧ Short s h ∧ ∀ x, Law (T x) (v x) (M x) (h x) := by
  obtain ⟨M,c,hM,hc,ok⟩ := SectionTerms.boxed (n:=n) (e:=fun _ => 2) (F:=fun x p z _ =>
    F x (p ⟨n x+2,by unfold params; omega⟩) (p ⟨n x+3,by unfold params; omega⟩) z)
    (H:=v) hn (Space.unaryConst s 2) hf hg spec
  have huge := hM.succ.radixPow hn.unarySucc.unarySucc.unarySucc.unarySucc
  obtain ⟨w,hw,bound⟩ := IntFamily.width hc huge
  refine ⟨M,w,hM,hw,fun x => ?_⟩
  have van : BoxBoundary.Vanishes (region (T x) (v x)) (M x) (c x) := by
    rw [← (spec x).feasible (mem x)]
    exact (ok x).2
  exact from_boundary van (ok x).1 (bound x)

theorem Law.increase {h' : ℕ} (law : Law T v M h) (le : h ≤ h') :
    Law T v M h' := by
  obtain ⟨q,nz,b,e⟩ := law
  exact ⟨q,nz,fun i hi j hj k hk =>
    (b i hi j hj k hk).trans (Nat.pow_le_pow_right (by decide) le),e⟩

theorem Law.certificate
    {X Y : Type} [MetricSpace X] [MetricSpace Y] {m : ℕ}
    {A K : Set X} {B L : Set Y} {f : (Fin l → ℝ) → X} {g : (Fin l → ℝ) → Y}
    {t : X → ℝ} {u : Y → ℝ} {r s : ℝ}
    {a : X → Fin m → ℝ} {b : Y → Fin m → ℝ}
    (law : Law T v M h)
    (H : Tail A t r) (J : Tail B u s)
    (ca : Continuous a) (cb : Continuous b)
    (hr : r ≤ (2^(firstBits h) : ℝ)) (hs : s ≤ (2^(lastBits M M h) : ℝ))
    (left : ∃ U, IsOpen U ∧ A = K ∩ U)
    (right : ∃ V, IsOpen V ∧ B = L ∩ V)
    (cf : Continuous f) (cg : Continuous g)
    (present : ∀ R S, Presents K L t u a b R S (T R S) f g v) :
    Certificate A B t u a b (2^(firstBits h)) (2^(lastBits M M h))
      ((2^(precisionBits M h) : ℝ)⁻¹) := by
  obtain ⟨q,nz,height,eq⟩ := law
  apply dyadic_certificate nz height
  intro R hR S hS
  obtain ⟨p,hp,e,low⟩ := local_cost H J ca cb (hr.trans hR) (hs.trans hS)
    left right cf cg (present R S)
  rw [← e]
  exact eq R S p hp low

#print axioms effective
#print axioms Law.certificate
end
end FiniteDrawing.FiniteZero.ContactRadius
