import Margin
import CoreExtent
import SparseBladeBasic

namespace FreeNet
noncomputable section
open SaddleMount
variable {E V : Type}

structure Grid (E V : Type) where
  r : ℝ
  imax : ℝ
  jmax : ℝ
  m : L E → ℝ
  n : R V → ℝ
  face : L E → R V → Pair

namespace Grid
variable (F : Grid E V)

structure Valid (G : Network E V) (j₀ : V) : Prop where
  small : Pair.Small F.r
  im : F.imax+1 ≤ 1/F.r
  jm : F.jmax+1 ≤ 1/F.r
  hm : ∀ l, |F.m l| ≤ 3
  hn : ∀ k, |F.n k| ≤ 3
  design : ∀ l k, (F.face l k).Design F.r
  rows : ∀ l k, 1 ≤ (F.face l k).i ∧ (F.face l k).i ≤ F.imax
  cols : ∀ l k, 1 ≤ (F.face l k).j ∧ (F.face l k).j ≤ F.jmax
  left : ∀ l k k', k' ≠ k → (F.face l k).OtherLeft (F.face l k')
  right : ∀ l k l', l' ≠ l → (F.face l k).OtherRight (F.face l' k)
  table : ∀ l k, G.rect j₀ l k =
    if (F.face l k).tested then some ((F.face l k).A,(F.face l k).B) else none

def insideL (l : L E) (y z : ℝ) :=
  0 < y ∧ y < F.jmax+1 ∧ z < F.r^6 ∧ (∀ k, (F.face l k).lower y < z) ∧
    ∃ k, (F.face l k).tested = true ∧ (F.face l k).openL F.r y z
def insideR (k : R V) (u w : ℝ) :=
  0 < u ∧ u < F.imax+1 ∧ -(F.r^6) < w ∧ (∀ l, w < (F.face l k).upper u) ∧
    ∃ l, (F.face l k).tested = true ∧ (F.face l k).openR F.r u w

def pose (a : State E V) (l : L E) (k : R V) :=
  (F.face l k).chart F.r (F.m l) (F.n k) (readL a l) (readR a k)

def free : Set (State E V) := {a | ∀ l k y z u w,
    F.insideL l y z → F.insideR k u w →
    (F.face l k).Lft (F.pose a l k) y z ≠ (F.face l k).Rgt (F.pose a l k) u w}

def separated : Set (State E V) := {a | ∀ l k y z u w,
    0 ≤ y → y ≤ F.jmax+1 → z ≤ F.r^6 → (∀ d, (F.face l d).lower y ≤ z) →
    0 ≤ u → u ≤ F.imax+1 → -(F.r^6) ≤ w → (∀ d, w ≤ (F.face d k).upper u) →
    ¬ Pair.Near F.r ((F.face l k).Lft (F.pose a l k) y z)
      ((F.face l k).Rgt (F.pose a l k) u w)}

variable {F} {G : Network E V} {j₀ : V}

theorem Valid.outer (D : F.Valid G j₀) : F.separated ⊆ F.free := by
  rintro a ha l k y z u w ⟨y₀,ym,hz,lhs,_⟩ ⟨u₀,um,hw,rhs,_⟩ eq
  apply ha l k y z u w y₀.le ym.le hz.le (fun i => (lhs i).le)
    u₀.le um.le hw.le (fun i => (rhs i).le)
  rw [eq]
  have := D.small.pos
  constructor <;> simp only [sub_self,abs_zero] <;> positivity

theorem Valid.weak (D : F.Valid G j₀) (hs : ∀ j, (G.gate j).simple)
    (a : State E V) (h : a ∈ F.free) (hb : ClosedBox a) : G.avoids j₀ a := by
  apply (G.read_table j₀ a hs).mp
  intro l k A B e ha hk
  rw [D.table] at e
  split at e
  case isFalse => contradiction
  case isTrue test =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have bounds := pair_bounds hb.1 hb.2.1 hb.2.2 l k
    let f := fun q => ∃ d, d ≠ k ∧ q = F.face l d
    let g := fun q => ∃ d, d ≠ l ∧ q = F.face d k
    have lft : ∀ q, f q → (F.face l k).OtherLeft q := by
      rintro _ ⟨d,hd,rfl⟩
      exact D.left l k d hd
    have rgt : ∀ q, g q → (F.face l k).OtherRight q := by
      rintro _ ⟨d,hd,rfl⟩
      exact D.right l k d hd
    obtain ⟨i₀,i₁⟩ := D.rows l k
    obtain ⟨j₀',j₁⟩ := D.cols l k
    obtain ⟨y,z,u,w,⟨a₁,a₂,a₃,a₄,a₅⟩,⟨b₁,b₂,b₃,b₄,b₅⟩,oL,oR,eq,_⟩ :=
      (D.design l k).sparse_core_crossing (D.hm l) (D.hn k) test ha hk
        (bounds.1.trans (by norm_num)) (bounds.2.trans (by norm_num))
        i₀ i₁ j₀' j₁ lft rgt
    refine h l k y z u w ⟨a₁,a₂,a₃,?_,k,test,oL⟩ ⟨b₁,b₂,b₃,?_,l,test,oR⟩ eq
    · intro d
      by_cases hd : d = k
      · subst d; exact a₄
      · exact a₅ _ ⟨d,hd,rfl⟩
    · intro d
      by_cases hd : d = l
      · subst d; exact b₄
      · exact b₅ _ ⟨d,hd,rfl⟩

theorem Valid.strong (D : F.Valid G j₀) (hs : ∀ j, (G.gate j).simple) :
    G.clear j₀ ⊆ F.separated := by
  intro a h l k y z u w hy ym hz hl hu um hw hr
  have bounds := pair_bounds h.1.1 h.1.2.1 h.1.2.2 l k
  have by' : |y| ≤ 1/F.r := by rw [abs_of_nonneg hy]; exact ym.trans D.jm
  have bu : |u| ≤ 1/F.r := by rw [abs_of_nonneg hu]; exact um.trans D.im
  have des := D.design l k
  obtain ⟨ext,lq,lq',rq,rq'⟩ := des.core_extent by' hz bu hw (hl k) (hr l)
  refine des.chart_clear ext lq lq' rq rq' (D.hm l) (D.hn k) bounds.1 bounds.2 ?_
  intro test
  exact G.margin hs h (l := l) (k := k) (by rw [D.table,test]; rfl)

theorem Valid.cores_iff [Finite E] [Finite V] (D : F.Valid G j₀)
    (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a) (S : Set (State E V))
    (lo : F.separated ⊆ S) (hi : S ⊆ F.free) :
    JoinedIn S (G.start a) Network.released ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  G.signal_iff j₀ hp ha S ((D.strong hs).trans lo)
    (fun r h => D.weak hs r (hi h))

end Grid
end
end FreeNet
