import DividerMotionRealize
import DividerMotionAtlas

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs
open SaddleShell SaddleShell.DividerMotion Set Real
open scoped Classical
variable {q : ℕ} {B : Type} {s t : Support q} {m : B → Support q}
  {i j : Panel q B} {u σ : ℝ}

theorem next_depth (h : order s t) : supportDepth t = supportDepth s + 1 := by
  rcases s with _|⟨(_|_),k⟩ <;> rcases t with _|⟨(_|_),l⟩ <;>
    simp only [order,next,rank,supportDepth] at * <;> omega

theorem chain {U : Type} (D : Layout q B U) (r : Bool) (h : order s t) :
    D.Keeps (D.base r (.inl t)) (D.base r (.inl s)) := by
  rcases s with _|⟨a,k⟩ <;> rcases t with _|⟨b,l⟩
  · exact (lt_irrefl _ h.2).elim
  · have hd := next_depth h
    exact .first r b l (by simp [supportDepth] at hd; exact hd)
  · exact (Nat.not_lt_zero _ h.2).elim
  · have hd := next_depth h
    have eq : a = b := by
      cases a <;> cases b <;> simp [order,next,rank,supportDepth] at * <;> omega
    subst b
    exact .next r a l k (by simp [supportDepth] at hd; exact hd)

theorem kept {U : Type} (D : Layout q B U) (r : Bool) (h : link D.mount i j) :
    D.Keeps (D.base r j) (D.base r i) := by
  rcases i with s|b
  · rcases j with t|c
    · exact chain D r h
    · change D.mount c = s at h
      subst s
      exact .attach r c
  · contradiction

structure Routing (m : B → Support q) (R : Blueprint (Panel q B)) : Prop where
  hub : R.hub = .inl none
  adj : ∀ i j, R.edge i j ↔ link m i j

namespace Routing
variable {R : Blueprint (Panel q B)} (W : Routing m R)

include W in
theorem path_length (s : Support q) : (R.path (.inl s)).length = supportDepth s := by
  suffices ∀ n, ∀ s : Support q, supportDepth s ≤ n →
      (R.path (.inl s)).length = supportDepth s from this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    rintro (_|⟨a,k⟩) h
    · rw [← W.hub,R.root]; rfl
    · simp [supportDepth] at h
  | succ n ih =>
    rintro (_|⟨a,k⟩) h
    · rw [← W.hub,R.root]; rfl
    have hne : (Sum.inl (some (a,k)) : Panel q B) ≠ R.hub := by rw [W.hub];simp
    obtain ⟨i,e⟩ := R.parent _ hne
    have hl := (W.adj _ _).mp e
    rcases i with s|b
    · have eq := next_depth (s := s) (t := some (a,k)) hl
      rw [R.path_eq _ _ e,List.length_cons,ih s (by omega),← eq]
    · contradiction

include W in
theorem chain_small (hσ : σ ∈ Icc (0:ℝ) 1) (hs : 60*(q:ℝ)*σ ≤ 1)
    (hg : ∀ s : Support q, s ≠ none → |(R.joint (.inl s)).angle u -
      (R.joint (.inl s)).start| ≤ σ) (h : R.edge i j) : Shallow (R.path i) u := by
  have he := (W.adj _ _).mp h
  rcases i with s|b
  · refine ⟨σ,hσ,?_,?_⟩
    · rw [W.path_length]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (support_bound s)) (by norm_num : (0:ℝ) ≤ 60)) hσ.1).trans hs
    suffices ∀ n, ∀ s : Support q, supportDepth s ≤ n →
        ∀ J ∈ R.path (.inl s), |J.angle u-J.start| ≤ σ from this _ s le_rfl
    intro n
    induction n with
    | zero =>
      rintro (_|⟨a,k⟩) hk
      · rw [← W.hub,R.root]; simp
      · simp [supportDepth] at hk
    | succ n ih =>
      rintro (_|⟨a,k⟩) hk
      · rw [← W.hub,R.root]; simp
      have hne : (Sum.inl (some (a,k)) : Panel q B) ≠ R.hub := by rw [W.hub];simp
      obtain ⟨p,hp⟩ := R.parent _ hne
      rw [R.path_eq _ _ hp]
      intro J hJ
      rcases List.mem_cons.mp hJ with rfl|hJ
      · exact hg _ (by simp)
      have hl := (W.adj _ _).mp hp
      rcases p with t|c
      · have eq := next_depth (s := t) (t := some (a,k)) hl
        exact ih t (by omega) J hJ
      · contradiction
  · contradiction

end Routing

variable [Fintype B] {μ t : ℝ} {T : Tree (Panel q B) μ t} {d : B → ℕ}

structure Naming (m : B → Support q) (d : B → ℕ) (T : Tree (Panel q B) μ t) where
  edge : ∀ i j, T.edge i j → link m i j
  count : ∀ i, (T.plate i).n + 1 = free m d i + joined m i
  idx : ∀ i, {k // 0 < ((T.plate i).K k).shift} ≃ Fin (free m d i)
  fixed : ∀ i k (hk : 0 < ((T.plate i).K k).shift), (T.plate i).fixed = some k →
    (⟨i, idx i ⟨k,hk⟩⟩ : Rim m d) = (cover m d).bridge

namespace Naming
variable (N : Naming m d T)
def name (i : Panel q B) : (T.plate i).Face → (cover m d).Face
  | .front => (cover m d).base false i
  | .back => (cover m d).base true i
  | .strip k h => (cover m d).strip ⟨i,N.idx i ⟨k,h⟩⟩

def labels : T.Labels (cover m d).Face where
  name := N.name
  adj := (cover m d).Adj
  symm := fun h => Or.symm h
  front i j h := .inr (kept _ false (N.edge i j h))
  back i j h := .inr (kept _ true (N.edge i j h))
  free i k h := .inl (Layout.Keeps.rim (D := cover m d) ⟨i,N.idx i ⟨k,h⟩⟩)
  bridge i k h he := by
    have a (x : Rim m d) (e : x = (cover m d).bridge) :
        (cover m d).Keeps ((cover m d).base true x.1) ((cover m d).strip x) := by
      subst x
      have hf : (cover m d).farEnd = (cover m d).strip (cover m d).bridge := by
        simp [Layout.farEnd,cover]
      rw [← hf]
      exact .bridge
    exact .inr (a _ (N.fixed i k h he))

def unpack : (cover m d).Face → Σ i, (T.plate i).Face
  | .inl (false,i) => ⟨i,.front⟩
  | .inl (true,i) => ⟨i,.back⟩
  | .inr (.inl ⟨i,k⟩) =>
    let s := (N.idx i).symm k
    ⟨i,.strip s.val s.property⟩
  | .inr (.inr z) => False.elim (Bool.false_ne_true z.property)

def names : (Σ i, (T.plate i).Face) ≃ (cover m d).Face where
  toFun x := N.name x.1 x.2
  invFun := N.unpack
  left_inv := by
    rintro ⟨i,(_|_|⟨k,h⟩)⟩
    · rfl
    · rfl
    · simp only [name,Layout.strip,unpack,Equiv.symm_apply_apply]
  right_inv := by
    rintro (⟨(_|_),i⟩|⟨i,k⟩|z)
    · rfl
    · rfl
    · simp [unpack,name,Layout.strip]
      exact (N.idx i).apply_symm_apply k
    · exact (Bool.false_ne_true z.property).elim

def degree (i : Panel q B) : (T.plate i).Face → ℕ
  | .front | .back => (T.plate i).n+1
  | .strip _ _ => 4

theorem side_count (i : Panel q B) (l : (T.plate i).Face) :
    degree i l = sides m d (N.name i l) := by
  cases l
  · exact N.count i
  · exact N.count i
  · rfl

include N in
theorem bound (h : ∀ f, sides m d f ≤ 12) (i : Panel q B) (l : (T.plate i).Face) :
    degree i l ≤ 12 := (N.side_count i l).trans_le (h _)

end Naming
#print axioms Routing.chain_small
#print axioms Naming.labels
#print axioms Naming.names
end FreeNet.Distributed.DividerTree.Slabs
