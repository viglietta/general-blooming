import DividerSpineMatch

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddlePolygon
open SaddleShell.DividerMotion (Original)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

namespace Matched
variable (A : Original) {e f : A.Edge}

theorem contains (i : A.Edge) : A.foot i ⊆ A.front := by
  rintro _ ⟨z,hz,_,rfl⟩
  exact ⟨z,hz,rfl⟩

theorem adjacent_corner (i : A.Edge) (b : Bool) :
    A.corner i b ∈ A.foot (A.angle i b) := by
  have e : A.corner i b = A.corner (A.angle i b) (!b) := by
    cases b <;> simp [Original.corner,Original.angle]
  rw [e]
  exact A.corner_mem _ _

theorem corner_ne (i : A.Edge) : A.corner i false ≠ A.corner i true := by
  intro e
  have f := A.frame.injective e
  simp only [Bool.false_eq_true,ite_false,ite_true,A.polygon.labels_next,Prod.mk.injEq] at f
  exact (A.polygon.edge_next _).diff (Subtype.ext (Prod.ext f.1 f.2.1))

theorem foot_inj : Function.Injective A.foot := by
  intro i j h
  obtain ⟨s,e⟩ := A.endpoints i A j h
  have ht (b : Bool) := A.frame.injective (e b)
  have eq (b : Bool) : (if b then i+1 else i) = (if s b then j+1 else j) := by
    have f := ht b
    simp only [Prod.mk.injEq] at f
    exact (A.polygon.labels _).injective (Subtype.ext (Prod.ext f.1 f.2.1))
  rcases h0 : s false with _|_
  · simpa [h0] using eq false
  have h1 : s true = false := by
    have n := s.injective.ne (show true ≠ false by decide)
    rw [h0] at n
    exact Bool.eq_false_of_not_eq_true n
  have a : i = j+1 := by simpa [h0] using eq false
  have b : i+1 = j := by simpa [h1] using eq true
  have v : i-1 = i+1 := by rw [b,a,add_sub_cancel_right]
  have c := congrArg (A.polygon.labels A.start) v
  rw [A.polygon.labels_prev,A.polygon.labels_next] at c
  exact (A.polygon.distinct _ c).elim

theorem adjacent_ne (i : A.Edge) (b : Bool) : A.angle i b ≠ i := by
  intro h
  have f := congrArg (A.polygon.labels A.start) h
  cases b
  · change A.polygon.labels _ (i-1) = _ at f
    rw [A.polygon.labels_prev] at f
    exact (A.polygon.edge_prev _).diff f
  · change A.polygon.labels _ (i+1) = _ at f
    rw [A.polygon.labels_next] at f
    exact (A.polygon.edge_next _).diff f.symm

end Matched

namespace Scheme
open Matched
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) (q : Blade I → ℝ)

def target (i j : Tile I) := if Z.link i j then j else i

def hit (i : Tile I) (e : (Z.panelAt S q i).Edge) (j : Tile I) :=
  (Z.link i j ∨ Z.link j i) ∧ (Z.panelAt S q i).foot e = Z.weld S (Z.target i j)

def tag (i : Tile I) (e : (Z.panelAt S q i).Edge) : Option (Tile I) :=
  if h : ∃ j, Z.hit S q i e j then some (Z.target i h.choose) else none

variable {S q} {i j k : Tile I} {e f : (Z.panelAt S q i).Edge}

theorem link_ne (h : Z.link i j) : i ≠ j := by
  intro eq
  subst i
  have := Z.rank h
  omega

theorem link_asymm (h : Z.link i j) : ¬ Z.link j i := by
  intro e
  have := Z.rank h
  have := Z.rank e
  omega

theorem incoming (h : Z.hit S q i e j) :
    i ≠ j ∧ (Z.panelAt S q i).foot e ⊆ (Z.panelAt S q j).front := by
  rw [h.2,target]
  rcases h.1 with u|u
  · rw [if_pos u]
    obtain ⟨k,hk⟩ := (Z.matched S q u).2
    rw [← hk]
    exact ⟨Z.link_ne u,contains _ _⟩
  · rw [if_neg (Z.link_asymm u)]
    obtain ⟨k,hk⟩ := (Z.matched S q u).1
    rw [← hk]
    exact ⟨(Z.link_ne u).symm,contains _ _⟩

theorem hit_unique (h : Front.Stage Z S q) (u : Z.hit S q i e j) (v : Z.hit S q i f k)
    (X : SaddleShell.Point) (he : X ∈ (Z.panelAt S q i).foot e)
    (hf : X ∈ (Z.panelAt S q i).foot f) : j = k ∧ e = f := by
  have eq := Z.no_triple S h (Z.incoming u).1 (Z.incoming v).1
    (contains _ _ he) ((Z.incoming u).2 he) ((Z.incoming v).2 hf)
  subst k
  exact ⟨rfl,foot_inj _ (u.2.trans v.2.symm)⟩

theorem tags (h : Front.Stage Z S q) (u : Z.hit S q i e j) :
    Z.tag S q i e = some (Z.target i j) ∧
    ∀ b, Z.tag S q i ((Z.panelAt S q i).angle e b) = none := by
  have hx : ∃ k, Z.hit S q i e k := ⟨j,u⟩
  constructor
  · rw [tag,dif_pos hx]
    have m := (Z.panelAt S q i).corner_mem e false
    rw [(Z.hit_unique h hx.choose_spec u _ m m).1]
  intro b
  apply dite_eq_right
  rintro ⟨k,v⟩
  have f := Z.hit_unique h u v _ ((Z.panelAt S q i).corner_mem e b)
    (adjacent_corner _ _ b)
  exact adjacent_ne _ e b f.2.symm

theorem bridge_tag (h : Front.Stage Z S q) :
    Z.tag S q (root I) (Z.spare S) = none := by
  apply dite_eq_right
  rintro ⟨j,hj⟩
  have m := (Z.panelAt S q (root I)).corner_mem (Z.spare S) false
  have f := Z.away S q (Z.incoming hj).1.symm ((Z.incoming hj).2 m)
  rw [Z.spare_spatial S q m] at f
  norm_num at f

#print axioms tags
#print axioms bridge_tag
end Scheme
end FreeNet.Distributed.Twelve
