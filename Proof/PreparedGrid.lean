import GridRobust
import VolumeMargin
import QuantStart
import QuantTree
import ApproxGenericDensity

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane TriangleTree.Deform Quant
namespace Grid
variable {α : Type} {e B p : ℕ} {f : α → R} {q : α → V}

theorem length_bound {x : R} {k : ℕ} (h : ‖x‖ ≤ 2^k) :
    len x ≤ (2:ℝ)^(2*(k+1)) := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
  have a {y : ℝ} (t : |y| ≤ 2^k) : y*y ≤ (2:ℝ)^(2*k) := by
    rw [←sq,mul_comm 2 k,pow_mul]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) t 2
  unfold len inner
  rw [Nat.mul_add,mul_one,pow_add]
  linarith only [a h.1,a h.2.1,a h.2.2,show (0:ℝ) ≤ 2^(2*k) by positivity]

def marginBits (B p : ℕ) := 6*(B+3) + 6*p

theorem Robust.geometry (g : Robust e B p f q) {x a b c d : α}
    (h : Four.distinct (x,a,b,c)) (k : Four.distinct (x,a,b,d)) :
    Geometry (marginBits B p) (B+3) (lift (q a)) (lift (q b)) (lift (q c))
      (lift (q d)) (lift (q x)) := by
  have size (i j : α) : len (lift (q i)-lift (q j)) ≤ (2:ℝ)^(2*(B+3)) :=
    span_points (length_bound (g.size i)) (length_bound (g.size j))
  have sep (i j : α) (ne : i ≠ j) : step (marginBits B p)^2 ≤ len (lift (q i)-lift (q j)) :=
    (step2_down (show p ≤ marginBits B p by unfold marginBits; omega)).trans (g.separation i j ne)
  have h' : a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ b ≠ a ∧ c ≠ a ∧ c ≠ b := h
  have k' : a ≠ x ∧ b ≠ x ∧ d ≠ x ∧ b ≠ a ∧ d ≠ a ∧ d ≠ b := k
  exact ⟨sep b a h'.2.2.2.1,sep c a h'.2.2.2.2.1,sep d b k'.2.2.2.2.2,size _ _,size _ _,
    directions (size a x) (size b x) (size c x) (size d x) (g.clear.triple_bound h)
      (g.clear.triple_bound k)⟩

theorem Robust.ready {t : Tagged α} (g : Robust e B p f q)
    (ht : t.proper) {a b c d : α} (hd : Four.distinct (a,b,c,d))
    (ha : t.free a) (hb : t.free b) (hc : t.free c) (hk : t.free d) :
    Prepared (marginBits B p) (B+3) (t.read (lift ∘ q)) (Tagged.quad (lift ∘ q) a b c d) := by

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
    exact ⟨⟨g.geometry h₁ h₂,g.geometry h₃ h₃⟩,
      L lt h₄ la lx lc ly,R rt h₅ rb rx rd ry⟩


#print axioms Robust.ready
end Grid
end SaddleMount.TrianglePair.Approx
end
