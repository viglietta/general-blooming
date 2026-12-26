import QuantStable

namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane TriangleTree.Deform Grid

def firstPlane (a b x anchor : V) (K : ℕ) : Plane :=
  let n := free (axis a b x K)
  (n,dot anchor n)

def firstMeet (a b c x : V) (K : ℕ) : Triple :=
  ⟨firstPlane a b x x K,firstPlane a c x a K,firstPlane b c x b K⟩

def firstBoundary (a b c d : V) (K : ℕ) : Boundary :=
  let m := firstMeet a d c b K
  let n := firstMeet a d b c K
  ⟨a,m.point,n.point,d,m.left.1,n.left.1,m.right.1,n.right.1⟩

def initialBits (k B p : ℕ) := requestBits k (marginBits B p) (B+3)
def initialWidth (B p K : ℕ) := B+1+p + (24*K+16)
def initialSize (B p K : ℕ) := 30*(6*initialWidth B p K+2)+10

theorem axis_free {a b x : V} (k : ℕ) (ne : crossR (lift a-lift x) (lift b-lift x) ≠ 0) :
    err (lift (free (axis a b x (k+4)))) (direction (crossR (lift a-lift x) (lift b-lift x))) ≤
      step k^2 := by
  have h := axis_error (k+4) ne
  have e := guard_bits k
  have p := free_error (direction_unit ne) h (by linarith only [e.1,sq_nonneg (step (k+4))])
  linarith only [p.2,e.2,sq_nonneg (step (k+4))]

theorem firstPlane_estimate {k m : ℕ} {a b x t : V}
    (ne : crossR (lift a-lift x) (lift b-lift x) ≠ 0)
    (h : inner (lift t-lift x) (direction (crossR (lift a-lift x) (lift b-lift x))) = 0)
    (ss : len (lift x-lift t) ≤ (2:ℝ)^(2*m)) :
    let P := firstPlane a b x t (k+m+5)
    err (lift P.1) (direction (crossR (lift a-lift x) (lift b-lift x))) ≤ step k^2 ∧
      residual P (lift x)^2 ≤ step k^2 := by
  have e := axis_free (k+m+1) ne
  exact ⟨e.trans (step2_down (by omega)),anchor_residual (free_unit _) h ss
    (by simp [err,len,inner]; positivity) e⟩

variable {α : Type} {e B p k K H : ℕ} {f : α → R} {g : α → V} {a b c d x : α}

theorem firstMeet_estimate (r : Robust e B p f g) (h : Four.distinct (x,a,b,c)) (k : ℕ) :
    let t := firstMeet (g a) (g b) (g c) (g x) (initialBits k B p)
    Seed (g a) t.point t.left.1 ∧ Seed t.point (g b) t.right.1 ∧
    err (lift t.point) (lift (g x)) ≤ step k^2 := by
  have size (i j : α) : len (lift (g i)-lift (g j)) ≤ (2:ℝ)^(2*(B+3)) :=
    span_points (length_bound (r.size i)) (length_bound (r.size j))
  obtain ⟨ab,ac,bc,sep⟩ := direction_bound (size a x) (size b x) (size c x) (size c x)
    (r.clear.triple_bound h) (r.clear.triple_bound h)
  have z₁ := firstPlane_estimate (k:=k+marginBits B p+3) ab (by simp [inner]) (size x x)
  have z₂ := firstPlane_estimate (k:=k+marginBits B p+3) ac (perpendicular _ _ _).1 (size x a)
  have z₃ := firstPlane_estimate (k:=k+marginBits B p+3) bc (perpendicular _ _ _).1 (size x b)
  intro t
  obtain ⟨nz,pt⟩ := meet_close (a:=t.base) (b:=t.left) (c:=t.right)
    (k:=k) (d:=marginBits B p) (free_unit _) (free_unit _) (free_unit _)
    (direction_unit ac) (direction_unit bc) sep z₁.1 z₂.1 z₃.1 z₁.2 z₂.2 z₃.2
  have eq := incidence nz
  exact ⟨⟨free_unit _,eq.2.1.symm⟩,⟨free_unit _,eq.2.2⟩,pt⟩

theorem firstBoundary_estimate (r : Robust e B p f g) (h : Four.distinct (a,b,c,d)) (k : ℕ) :
    Acc k (firstBoundary (g a) (g b) (g c) (g d) (initialBits k B p))
      (Tagged.quad (lift ∘ g) a b c d) := by
  have e : b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := h
  obtain ⟨ba,ca,da,cb,db,dc⟩ := e
  have t₁ : Four.distinct (b,a,d,c) := ⟨ba.symm,db,cb,da,ca,dc.symm⟩
  have t₂ : Four.distinct (c,a,d,b) := ⟨ca.symm,dc,cb.symm,da,ba,db.symm⟩
  obtain ⟨ab,bd,hb⟩ := firstMeet_estimate r t₁ k
  obtain ⟨ac,cd,hc⟩ := firstMeet_estimate r t₂ k
  have same (x : R) : err x x ≤ step k^2 := by simp [err,len,inner]; positivity
  exact ⟨same _,hb,hc,same _,⟨ab,ac,bd,cd⟩⟩

theorem firstBoundary_size (r : Robust e B p f g) (a b c d : α) (K : ℕ) :
    (firstBoundary (g a) (g b) (g c) (g d) K).Small (initialSize B p K) := by
  let w := initialWidth B p K
  have h (i) : Bound w (g i) := (r.height i).mono (by unfold w initialWidth; omega)
  have unit (u v x : V) : Bound w (free (axis u v x K)) :=
    (quantize_small _ _).free.mono (by unfold w initialWidth; omega)
  have meetB (i j l x : α) :
      Bound (initialSize B p K) (firstMeet (g i) (g j) (g l) (g x) K).point :=
    meet_height (a:=firstPlane (g i) (g j) (g x) (g x) K)
      (b:=firstPlane (g i) (g l) (g x) (g i) K) (c:=firstPlane (g j) (g l) (g x) (g j) K)
      (anchor_height (h x) (unit _ _ _)) (anchor_height (h i) (unit _ _ _))
      (anchor_height (h j) (unit _ _ _))
  have l : w ≤ initialSize B p K := by unfold w initialSize; omega
  exact ⟨(h a).mono l,meetB _ _ _ _,meetB _ _ _ _,(h d).mono l,
    (unit _ _ _).mono l,(unit _ _ _).mono l,(unit _ _ _).mono l,(unit _ _ _).mono l⟩

def fixedStart (g : α → V) (B p H : ℕ) (a b c d : α) : Boundary :=
  firstBoundary (g a) (g b) (g c) (g d) (initialBits (stableAllowance B p H) B p)

theorem fixed_stable (q : Robust e B p f g) (hd : Four.distinct (a,b,c,d)) (H : ℕ) :
    let s := fixedStart g B p H a b c d
    s.Valid ∧ s.Small (initialSize B p (initialBits (stableAllowance B p H) B p)) ∧
      (Quad.lifted s).within (step (stableBits B p)) (Tagged.quad (lift ∘ g) a b c d) ∧
      ∀ t : Tagged α, t.proper → t.free a → t.free b → t.free c → t.free d →
        depth (t.read f) ≤ H →
        Realizes s (step (stableBits B p)) (stableAllowance B p H) (t.read (lift ∘ g))
          (instructions g (stableAllowance B p H) t a b c d) := by
  have acc := firstBoundary_estimate q hd (stableAllowance B p H)
  have good := stable_start acc
  exact ⟨good.1,firstBoundary_size q _ _ _ _ _,good.2,
    fun _ ht ha hb hc he dep => realize_stable q hd ht ha hb hc he dep acc⟩

#print axioms fixed_stable
end SaddleMount.TrianglePair.Approx.Quant
