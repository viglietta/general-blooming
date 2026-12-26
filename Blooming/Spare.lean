import SpareBounds

noncomputable section
namespace FreeNet
open SaddleKin Set
variable {E V : Type} [Fintype E] [Fintype V]

def behind (T : ℝ) : Set Plane := {p | -17*T/10 < p.1+p.2 ∨ p ∈ spare T}

theorem convex_behind (T : ℝ) : Convex ℝ (behind T) := by
  intro x hx y hy a b ha hb e
  rcases ha.eq_or_lt with ha'|ha'
  · rw [← ha',zero_add] at e
    simpa [← ha',e] using hy
  rcases hb.eq_or_lt with hb'|hb'
  · rw [← hb',add_zero] at e
    simpa [← hb',e] using hx
  simp only [behind,spare,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hx hy ⊢
  have lo : ∀ v ∈ behind T, -17*T/10 ≤ v.1+v.2 :=
    fun _ p => p.elim (fun h => h.le) (fun h => h.1.ge)
  rcases hx with hx|⟨hx,lx,rx⟩
  · left
    have j : -17*T/10 ≤ y.1+y.2 := lo _ hy
    linarith [mul_lt_mul_of_pos_left hx ha',mul_le_mul_of_nonneg_left j hb,
      congrArg (· * T) e]
  rcases hy with hy|⟨hy,ly,ry⟩
  · left
    linarith [congrArg (a * ·) hx,mul_lt_mul_of_pos_left hy hb',congrArg (· * T) e]
  right
  refine ⟨?_,?_,?_⟩
  · linarith [congrArg (a * ·) hx,congrArg (b * ·) hy,congrArg (· * T) e]
  · linarith [mul_le_mul_of_nonneg_left lx ha,mul_le_mul_of_nonneg_left ly hb,congrArg (· * T) e]
  · linarith [mul_le_mul_of_nonneg_left rx ha,mul_le_mul_of_nonneg_left ry hb,congrArg (· * T) e]

theorem spare_exposed (E V : Type) [Fintype E] [Fintype V] :
    let T := 1/(rho E V)^40
    (∀ v ∈ root E V, -17*T/10 ≤ v.1+v.2) ∧
    {v ∈ root E V | v.1+v.2 = -17*T/10} = spare T := by
  intro T
  let s := sc E V
  have h : root E V ⊆ behind T := by
    apply convexHull_min _ (convex_behind T)
    rintro v (hv|hv)
    · exact Or.inr hv
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
    have e := Side.shallow s (short_index i) hi.2
    have p := Side.line_low s (side i) (range i).1 (range i).2 e
    rw [← hi.1] at p
    have eq : v.1+v.2 = (xy (side i) v).1+(xy (side i) v).2 := by
      cases side i <;> simp [xy,add_comm]
    left
    rw [eq]
    unfold T
    linarith [s.big,s.tall]
  refine ⟨fun v hv => (h hv).elim (fun k => k.le) (fun k => k.1.ge),?_⟩
  ext v
  exact ⟨fun p => (h p.1).resolve_left p.2.symm.not_lt,
    fun p => ⟨subset_convexHull ℝ _ (Or.inl p),p.1⟩⟩

theorem remote (G : Network E V) (j₀ : V) (x : Pin E V → ℝ) (i : Pin E V)
    {P Q : SaddleShell.Point} (hp : P ∈ front G j₀ (asSpin x) i)
    (hq : Q.1+Q.2.1 = -17*(1/(rho E V)^40)/10) :
    ((rho E V)^47)^2 ≤ SaddleShell.sqDist P Q := by
  have h : -(6/5)*(1/(rho E V)^40) ≤ P.1+P.2.1 := by
    obtain ⟨⟨y,z⟩,hy,rfl⟩ := hp
    simp only [coords,placement]
    exact Side.front_low (sc E V) (side i) (range i).1 (range i).2 (short_index i)
      (tall_mount E V) (as_panel hy) _
  have hh := sc E V
  have big : 5 ≤ 1/(rho E V)^40 := by linarith [hh.big,hh.tall]
  have small : rho E V ^ 47 ≤ 1 :=
    pow_le_one₀ (tiny E V).pos.le (by linarith [(tiny E V).tiny])
  have small' := pow_le_one₀ (pow_nonneg (tiny E V).pos.le 47) small (n := 2)
  have bound : 2 ≤ (P.1-Q.1)+(P.2.1-Q.2.1) := by linarith
  unfold SaddleShell.sqDist
  nlinarith only [bound,small',sq_nonneg ((P.1-Q.1)-(P.2.1-Q.2.1)),sq_nonneg (P.2.2-Q.2.2)]

#print axioms FreeNet.remote
#print axioms FreeNet.spare_exposed
end FreeNet
