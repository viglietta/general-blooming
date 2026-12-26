import ApproxTree
import SolverDeformAdjust
import SolverDeformCurve

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open EffectivePlane TriangleTree.Deform

theorem basis_general {α : Type} (f : α → ℝ) (inj : Function.Injective f) :
    General (fun i => basis (f i)) := by
  intro i hi
  obtain ⟨a,b,c,d,e,g⟩ := hi
  unfold Four.test
  rw [vandermonde]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (inj.ne a)) (sub_ne_zero.mpr (inj.ne b)))
    (sub_ne_zero.mpr (inj.ne c))) (sub_ne_zero.mpr (inj.ne d)))
    (sub_ne_zero.mpr (inj.ne e))) (sub_ne_zero.mpr (inj.ne g))) (by norm_num)

theorem general_near {α : Type} [Fintype α] (f : α → R) {ε : ℝ} (e : 0 < ε) :
    ∃ g : α → R, General g ∧ ∀ i, dist (g i) (f i) < ε := by
  let r := fun i => ((Fintype.equivFin α i).val : ℝ)
  have h : Function.Injective r := by
    intro i j eq
    apply (Fintype.equivFin α).injective
    unfold r at eq
    exact Fin.ext (by exact_mod_cast eq)
  obtain ⟨a,b,_⟩ := adjustment (basis_general r h) f e
  exact ⟨_,a,b⟩

theorem general_triple {α : Type} {f : α → R} (h : General f)
    {x a b c : α} (d : Four.distinct (x,a,b,c)) :
    triple (f a - f x) (f b - f x) (f c - f x) ≠ 0 := by
  have e : triple (f a - f x) (f b - f x) (f c - f x) = Four.test f (x,a,b,c) := by
    simp only [triple,crossR,inner,Four.test,orient,SaddleShell.volume]
    ring
  rw [e]
  exact h _ d

def Quad.within (ε : ℝ) (p q : Quad) : Prop :=
  dist p.a q.a < ε ∧ dist p.b q.b < ε ∧ dist p.c q.c < ε ∧ dist p.d q.d < ε

def Pattern.within (ε : ℝ) : Pattern → Pattern → Prop
  | .endBranch, .endBranch => True
  | .split a b l r, .split x y p q =>
      dist a x < ε ∧ dist b y < ε ∧ l.within ε p ∧ r.within ε q
  | _, _ => False

inductive Tagged (α : Type) where
  | tip
  | fork (x y : α) (left right : Tagged α)

namespace Tagged
variable {α β : Type}

def read (f : α → R) : Tagged α → Pattern
  | .tip => .endBranch
  | .fork x y l r => .split (f x) (f y) (l.read f) (r.read f)

def quad (f : α → R) (a b c d : α) : Quad := ⟨f a,f b,f c,f d⟩

def free (a : α) : Tagged α → Prop
  | .tip => True
  | .fork x y l r => a ≠ x ∧ a ≠ y ∧ l.free a ∧ r.free a

def proper : Tagged α → Prop
  | .tip => True
  | .fork x y l r =>
    x ≠ y ∧ l.free x ∧ l.free y ∧ r.free x ∧ r.free y ∧ l.proper ∧ r.proper

def rename (j : α → β) : Tagged α → Tagged β
  | .tip => .tip
  | .fork x y l r => .fork (j x) (j y) (l.rename j) (r.rename j)

theorem read_rename (t : Tagged α) (j : α → β) (g : β → R) :
    (t.rename j).read g = t.read (g ∘ j) := by
  induction t with
  | tip => rfl
  | fork x y l r L R => simp [read,rename,L,R]

theorem free_rename (t : Tagged α) (j : α → β) (b : β) (h : ∀ x, b ≠ j x) :
    (t.rename j).free b := by
  induction t with
  | tip => trivial
  | fork x y l r L R => exact ⟨h x,h y,L,R⟩

theorem free_preserved {t : Tagged α} {j : α → β} (h : Function.Injective j)
    {x : α} (hx : t.free x) : (t.rename j).free (j x) := by
  induction t with
  | tip => trivial
  | fork a b l r L R =>
    obtain ⟨p,q,m,n⟩ := hx
    exact ⟨h.ne p,h.ne q,L m,R n⟩

theorem proper_rename {t : Tagged α} {j : α → β} (h : Function.Injective j)
    (ht : t.proper) : (t.rename j).proper := by
  induction t with
  | tip => trivial
  | fork x y l r L R =>
    obtain ⟨ne,a,b,c,d,p,q⟩ := ht
    exact ⟨h.ne ne,free_preserved h a,free_preserved h b,free_preserved h c,
      free_preserved h d,L p,R q⟩

theorem read_close {f g : α → R} {ε : ℝ} (h : ∀ i, dist (g i) (f i) < ε)
    (t : Tagged α) : (t.read g).within ε (t.read f) := by
  induction t with
  | tip => trivial
  | fork x y l r L R => exact ⟨h x,h y,L,R⟩

theorem regular {t : Tagged α} {f : α → R} (hf : General f)
    (ht : t.proper) {a b c d : α} (hd : Four.distinct (a,b,c,d))
    (ha : t.free a) (hb : t.free b) (hc : t.free c) (hk : t.free d) :
    (t.read f).regular (quad f a b c d) := by
  induction t generalizing a b c d with
  | tip => trivial
  | fork x y l r L R =>
    have h : b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := hd
    obtain ⟨ba,ca,da,cb,db,dc⟩ := h
    obtain ⟨ne,lx,ly,rx,ry,lt,rt⟩ := ht
    obtain ⟨ax,ay,la,ra⟩ := ha
    obtain ⟨bx,by',lb,rb⟩ := hb
    obtain ⟨cx,cy,lc,rc⟩ := hc
    obtain ⟨dx,dy,ld,rd⟩ := hk
    have h₁ : Four.distinct (x,a,b,c) := ⟨ax,bx,cx,ba,ca,cb⟩
    have h₂ : Four.distinct (x,a,b,d) := ⟨ax,bx,dx,ba,da,db⟩
    have h₃ : Four.distinct (y,c,d,x) := ⟨cy,dy,ne,dc,cx.symm,dx.symm⟩
    have h₄ : Four.distinct (a,x,c,y) := ⟨ax.symm,ca,ay.symm,cx,ne.symm,cy.symm⟩
    have h₅ : Four.distinct (b,x,d,y) := ⟨bx.symm,db,by'.symm,dx,ne.symm,dy.symm⟩
    exact ⟨⟨general_triple hf h₁,general_triple hf h₂,general_triple hf h₃⟩,
      L lt h₄ la lx lc ly,R rt h₅ rb rx rd ry⟩

theorem simultaneous [Fintype α] (f : α → R) {ε : ℝ} (e : 0 < ε) :
    ∃ g : α → R, General g ∧ (∀ i, dist (g i) (f i) < ε) ∧
      ∀ (t : Tagged α) (a b c d : α), t.proper → Four.distinct (a,b,c,d) →
        t.free a → t.free b → t.free c → t.free d →
        (t.read g).regular (quad g a b c d) ∧ (t.read g).within ε (t.read f) := by
  obtain ⟨g,h,k⟩ := general_near f e
  exact ⟨g,h,k,fun _ _ _ _ _ p q x y z w => ⟨regular h p q x y z w,read_close k _⟩⟩

end Tagged

#print axioms general_near
#print axioms Tagged.simultaneous

end SaddleMount.TrianglePair.Approx
end
