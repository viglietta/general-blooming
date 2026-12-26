import DividerMotionLayout

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} {i j : Panel q B}

structure Actual (m : B → Support q) (T : Tree (Panel q B) μ t) where
  hub : T.hub = .inl none
  adj : ∀ i j, T.edge i j ↔ link m i j
  dock : T.Bridge

abbrev Edges (T : Tree (Panel q B) μ t) :=
  Σ i, {k // 0 < ((T.plate i).K k).shift}

namespace Actual
variable (X : Actual m T)

def layout : Layout q B (Edges T) where
  mount := m
  owner := Sigma.fst
  bridge := ⟨T.hub,X.dock.edge,X.dock.positive⟩
  atHub := X.hub
  split _ := false

def name (i : Panel q B) : (T.plate i).Face → X.layout.Face
  | .front => X.layout.base false i
  | .back => X.layout.base true i
  | .strip k h => X.layout.strip ⟨i,k,h⟩

theorem fixed (i : Panel q B) (k : (T.plate i).Edge) (h : 0 < ((T.plate i).K k).shift)
    (he : (T.plate i).fixed = some k) :
    (⟨i,k,h⟩ : Edges T) = X.layout.bridge := by
  by_cases hi : i = T.hub
  · subst i
    rw [X.dock.fixed] at he
    obtain rfl := Option.some.inj he
    rfl
  rw [T.noBridge _ hi] at he
  contradiction

def labels : T.Labels X.layout.Face where
  name := X.name
  adj := X.layout.Adj
  symm := fun h => Or.symm h
  front i j h := .inr (kept _ false ((X.adj i j).mp h))
  back i j h := .inr (kept _ true ((X.adj i j).mp h))
  free i k h := .inl (Layout.Keeps.rim (D := X.layout) ⟨i,k,h⟩)
  bridge i k h e := by
    have a (x : Edges T) (hx : x = X.layout.bridge) :
        X.layout.Keeps (X.layout.base true x.1) (X.layout.strip x) := by
      subst x
      have h1 : X.layout.farEnd = X.layout.strip X.layout.bridge := by
        simp [Layout.farEnd,layout]
      rw [← h1,show X.layout.bridge.1 = Sum.inl none from X.hub]
      exact .bridge
    exact .inr (a _ (X.fixed i k h e))

def unpack : X.layout.Face → Σ i, (T.plate i).Face
  | .inl (false,i) => ⟨i,.front⟩
  | .inl (true,i) => ⟨i,.back⟩
  | .inr (.inl ⟨i,k,h⟩) => ⟨i,.strip k h⟩
  | .inr (.inr z) => False.elim (Bool.false_ne_true z.property)

def names : (Σ i, (T.plate i).Face) ≃ X.layout.Face where
  toFun x := X.name x.1 x.2
  invFun := X.unpack
  left_inv := by rintro ⟨i,(_|_|⟨k,h⟩)⟩ <;> rfl
  right_inv := by
    rintro (⟨(_|_),i⟩|⟨i,k,h⟩|z)
    · rfl
    · rfl
    · rfl
    · exact (Bool.false_ne_true z.property).elim

def degree : X.layout.Face → ℕ
  | .inl (_,i) => (T.plate i).n+1
  | .inr _ => 4

theorem twelve (h : ∀ i, (T.plate i).n+1 ≤ 12) (f : X.layout.Face) :
    X.degree f ≤ 12 := by
  rcases f with ⟨r,i⟩|_
  · exact h _
  · exact (by decide : 4 ≤ 12)

theorem linear [Fintype B] (h : ∀ i, (T.plate i).n+1 ≤ 12) :
    Fintype.card X.layout.Face ≤ 14 * (1 + 2*q + Fintype.card B) := by
  have hE : Fintype.card (Edges T) ≤ 12 * Fintype.card (Panel q B) := by
    let f : Edges T → Fin 12 × Panel q B := fun z =>
      (⟨z.2.val.val,z.2.val.isLt.trans_le (h z.1)⟩,z.1)
    have hi : Function.Injective f := by
      rintro ⟨i,k⟩ ⟨j,l⟩ he
      have eq : i = j := congrArg Prod.snd he
      subst j
      have e : k = l := Subtype.ext (Fin.ext (congrArg (fun y => y.1.val) he))
      rw [e]
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hi
  have hp : Fintype.card (Panel q B) = 1 + 2*q + Fintype.card B := by
    simp only [Panel,Support,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
    omega
  have hz : Fintype.card {x // X.layout.split x = true} = 0 := by simp [layout]
  rw [X.layout.face_count,hz]
  rw [hp] at hE
  omega

theorem contact (h : ∀ v ∈ UnitRange, T.Safe v)
    {p : (T.plate i).Mark} {r : (T.plate j).Mark}
    {l : (T.plate i).Face} {k : (T.plate j).Face}
    (hp : p.on l) (hr : r.on k) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 4)
    (e : X.dock.bloom p u = X.dock.bloom r u) :
    p.openAt 1 = r.openAt 1 ∧ X.labels.linked (p.openAt 1) (X.name i l) (X.name j k) :=
  X.labels.bloom X.dock h hp hr hu e

end Actual

namespace Routing
variable {R : Blueprint (Panel q B)} (W : Routing m R) {η δ : ℝ}

def shell (g : R.Good μ η δ) (L : R.Landing η) : Actual m g.tree :=
  ⟨W.hub,W.adj,g.bridge L⟩

include W in
theorem realize [Fintype B] (he : 0 < η) (hd : 0 < δ) (L : R.Landing η)
    (h : ∀ i, (R.panel i).polygon.verts.card ≤ 12) :
    ∃ μ, ∃ g : R.Good μ η δ,
      let X := W.shell g L
      X.layout.IsTree ∧ (∀ f, X.degree f ≤ 12) ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*q + Fintype.card B) ∧
      (∀ u, R.Safe η u → g.tree.Safe u) ∧
      (∀ i j, ∀ e : g.tree.edge i j, Nonempty ((g.tree.fit i j e).Seam)) := by
  obtain ⟨μ,g⟩ := R.scale he hd
  have hh (i) : (g.tree.plate i).n + 1 ≤ 12 := (g.count i).trans_le (h i)
  exact ⟨μ,g,(W.shell g L).layout.tree,(W.shell g L).twelve hh,(W.shell g L).linear hh,
    fun _ => g.safe,fun _ _ e => ⟨g.seam e⟩⟩

end Routing
#print axioms Actual.contact
#print axioms Actual.names
#print axioms Routing.realize
end FreeNet.Distributed.DividerTree.Slabs
