import Orbit

namespace FreeNet.Layout
noncomputable section
open SaddleMount
variable {E V : Type} (d : Layout E V)

def ptL (l : L E) (y z : ℝ) : SaddleKin.V :=
  let k := 2*d.r^20*d.row l
  ⟨d.row l + Pair.slope d.r k (d.A l)*y + k*z, y, z⟩
def ptR (k : R V) (u w : ℝ) : SaddleKin.V :=
  let l := 2*d.r^20*d.col k
  ⟨u, d.col k + Pair.slope d.r l (d.B k)*u - l*w, w⟩

def pinL (l : L E) := SaddleKin.leftH (1/d.r^3) (d.r^10)
  (SaddleKin.intercept (d.row l) (2*d.r^20*d.row l) (1/d.r^3) (d.r^10)) (d.A l) 0
def pinR (k : R V) := SaddleKin.rightH (1/d.r^3) (d.r^10)
  (SaddleKin.intercept (d.col k) (2*d.r^20*d.col k) (-(1/d.r^3)) (d.r^10)) (d.B k) 0

def rotL (b : Angles E V) (l : L E) (y z : ℝ) :=
  turnAt (d.dir (.inl l)) (b (.inl l)) (d.pinL l) (d.ptL l y z)

def rotR (b : Angles E V) (k : R V) (u w : ℝ) :=
  turnAt (d.dir (.inr k)) (b (.inr k)) (d.pinR k) (d.ptR k u w)

variable (G : Network E V) (j₀ : V)

def openCores : Set (Angles E V) := {b | d.circle b ∧
  ∀ l k y z u w, (d.build G j₀).insideL l y z → (d.build G j₀).insideR k u w →
    d.rotL b l y z ≠ d.rotR b k u w}

theorem placeL (a : State E V) (l : L E) (k : R V) (y z : ℝ) :
    let F := d.build G j₀
    d.rotL (d.angles a) l y z = ((F.face l k).Lft (F.pose a l k) y z).spatial := by
  have h := Pair.leftTurn_eq (A := d.A l) ((d.valid G j₀).design l k) rfl rfl
    (d.build G j₀ |>.n k) (readL a l) (readR a k) y z
  change d.rotL (d.angles a) l y z =
    (((d.build G j₀).face l k).Lft ((d.build G j₀).pose a l k) y z).spatial
  refine Eq.trans ?_ h
  unfold Pair.leftTurn
  rw [show (d.build G j₀).r ^ 27 * readL a l / 2 = d.q * readL a l by
    change d.r^27 * _ / 2 = _
    unfold q
    ring]
  rfl

theorem placeR (a : State E V) (l : L E) (k : R V) (u w : ℝ) :
    let F := d.build G j₀
    d.rotR (d.angles a) k u w = ((F.face l k).Rgt (F.pose a l k) u w).spatial := by
  have h := Pair.rightTurn_eq (B := d.B k) ((d.valid G j₀).design l k) rfl rfl
    (d.build G j₀ |>.m l) (readL a l) (readR a k) u w
  change d.rotR (d.angles a) k u w =
    (((d.build G j₀).face l k).Rgt ((d.build G j₀).pose a l k) u w).spatial
  refine Eq.trans ?_ h
  unfold Pair.rightTurn
  rw [show (d.build G j₀).r ^ 27 * readR a k / 2 = d.q * readR a k by
    change d.r^27 * _ / 2 = _
    unfold q
    ring]
  rfl

theorem angle_test (a : State E V) :
    d.angles a ∈ d.openCores G j₀ ↔ a ∈ (d.build G j₀).free := by
  constructor
  · intro h l k y z u w hl hr eq
    apply h.2 l k y z u w hl hr
    rw [d.placeL G j₀ a l k,d.placeR G j₀ a l k,eq]
  · intro h
    refine ⟨fun i => Spin.valid_dial _ _ _, ?_⟩
    intro l k y z u w hl hr eq
    rw [d.placeL G j₀ a l k,d.placeR G j₀ a l k] at eq
    apply h l k y z u w hl hr
    exact (show Function.Injective Vector.spatial by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h'
      simpa [Vector.spatial] using h') eq

end
end FreeNet.Layout
