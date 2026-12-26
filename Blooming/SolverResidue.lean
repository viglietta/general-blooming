import SolverShortDiv

namespace Bridge.Workspace
open Complexity

def reduced (a : ℤ) (m : ℕ) := (a % (m : ℤ)).toNat

theorem reduced_cast (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (reduced a m : ℤ) = a % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem reduced_lt (a : ℤ) {m : ℕ} (hm : 0 < m) : reduced a m < m := by
  have h := Int.emod_lt_of_pos a (show 0 < (m : ℤ) by omega)
  rw [← reduced_cast _ hm] at h
  omega

theorem reduced_nat (a m : ℕ) : reduced a m = a % m := rfl

theorem reduced_add (a b : ℤ) {m : ℕ} (hm : 0 < m) :
    (reduced a m + reduced b m) % m = reduced (a+b) m := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_add,reduced_cast a hm,reduced_cast b hm,
    reduced_cast _ hm,← Int.add_emod]

theorem reduced_mul (a b : ℤ) {m : ℕ} (hm : 0 < m) :
    (reduced a m * reduced b m) % m = reduced (a*b) m := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_mul,reduced_cast a hm,reduced_cast b hm,
    reduced_cast _ hm,← Int.mul_emod]

theorem reduced_neg (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (m - reduced a m) % m = reduced (-a) m := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_sub (reduced_lt a hm).le,reduced_cast a hm,
    reduced_cast _ hm,Int.sub_emod_emod,Int.sub_emod_left]

theorem reduced_pow (a : ℤ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    reduced a m ^ n % m = reduced (a^n) m := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,← Nat.mod_mul_mod,ih,reduced_mul _ _ hm]

def Residues {X : Type} (s : X → Word) (a : X → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {m : Y → ℕ},
    Space u (fun y => s (x y)) → Short u m → (∀ y, 0 < m y) →
    Short u (fun y => reduced (a (x y)) (m y))

variable {X Y : Type} {s : X → Word} {t : Y → Word} {a b : X → ℤ} {n m : X → ℕ}

theorem Short.residues (h : Short s n) : Residues s (fun x => (n x : ℤ)) := by
  intro Y u x m ctx hm _
  exact ((h.lift x ctx).rem hm).change fun _ => (reduced_nat _ _).symm

namespace Residues

theorem get (ha : Residues s a) (hm : Short s m) (pos : ∀ x, 0 < m x) :
    Short s (fun x => reduced (a x) (m x)) := ha id (Space.id s) hm pos

theorem lift (ha : Residues s a) (x : Y → X) (ctx : Space t (fun y => s (x y))) :
    Residues t (fun y => a (x y)) := by
  intro Z u w m h hm pos
  exact ha (fun z => x (w z)) (ctx.lift w h) hm pos

theorem pull (ha : Residues s a) (x : Y → X) :
    Residues (fun y => s (x y)) (fun y => a (x y)) :=
  lift ha x (Space.id _)

theorem change (ha : Residues s a) (e : ∀ x, a x = b x) : Residues s b := (funext e) ▸ ha

theorem add (ha : Residues s a) (hb : Residues s b) :
    Residues s (fun x => a x + b x) := by
  intro Y u x m ctx hm pos
  exact (((ha x ctx hm pos).add (hb x ctx hm pos)).rem hm).change
    fun y => reduced_add _ _ (pos y)

theorem mul (ha : Residues s a) (hb : Residues s b) :
    Residues s (fun x => a x * b x) := by
  intro Y u x m ctx hm pos
  exact (((ha x ctx hm pos).mul (hb x ctx hm pos)).rem hm).change
    fun y => reduced_mul _ _ (pos y)

theorem neg (ha : Residues s a) : Residues s (fun x => -a x) := by
  intro Y u x m ctx hm pos
  exact ((hm.sub (ha x ctx hm pos)).rem hm).change fun y => reduced_neg _ (pos y)

theorem sub (ha : Residues s a) (hb : Residues s b) :
    Residues s (fun x => a x - b x) := by
  simp only [sub_eq_add_neg]
  exact add (b:=fun x => -b x) ha (neg hb)

theorem const (s : X → Word) (a : ℤ) : Residues s (fun _ => a) := by
  have eq : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
  rw [eq]
  intro Y u x m ctx hm pos
  exact sub (a:=fun _ => (a.toNat : ℤ)) (b:=fun _ => ((-a).toNat : ℤ))
    (Short.const s a.toNat).residues (Short.const s (-a).toNat).residues x ctx hm pos

theorem pow (ha : Residues s a) (hn : Short s n) : Residues s (fun x => a x ^ n x) := by
  intro Y u x m ctx hm pos
  exact ((ha x ctx hm pos).powRem (hn.lift x ctx) hm pos).change
    fun y => reduced_pow _ _ (pos y)

theorem cond {p : X → Bool} (hp : Space s (fun x => [p x])) (ha : Residues s a)
    (hb : Residues s b) : Residues s (fun x => if p x then a x else b x) := by
  intro Y u x m ctx hm pos
  apply (Short.cond (hp.lift x ctx) (ha x ctx hm pos) (hb x ctx hm pos)).change
  intro y
  dsimp only
  cases p (x y) <;> rfl

#print axioms get
#print axioms const
#print axioms mul
#print axioms pow
#print axioms cond
end Residues
end Bridge.Workspace
