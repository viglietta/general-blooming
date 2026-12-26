import QuantWingStart

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform

variable {α : Type} {e B p k K b : ℕ} {f : α → R} {g : α → V} {w : Window α} {s : Boundary}

theorem unit_small (u v x : V) (K : ℕ) : Bound (10*K+16) (unit u v x K) :=
  free_bound (quantize_small _ _)

theorem head_height {P Q n D : V} (a b' c d x : V) (t : 10*K+16 ≤ b)
    (hp : Bound b P) (hq : Bound b Q) (hn : Bound b n) (hd : Bound b D) :
    (headPlanes a b' c d x K P Q n D).Small (pcost b) := by
  have plane (i j r : V) {u : V} (hu : Bound b u) : planeBound (pcost b) (firstPlane i j r u K) :=
    let v := (unit_small i j r K).mono t
    ⟨v.mono (by unfold pcost; omega),(hu.inner v).mono (by unfold pcost; omega)⟩
  exact ⟨small_pencil hp hq hn ((quantize_small _ _).mono (by omega)),plane _ _ _ hp,plane _ _ _ hd⟩

def headSize (b K : ℕ) := mcost (mcost (b+(10*K+16)))

theorem first_size (w : Window α) (K : ℕ) (t : ∀ i, Bound b (g i)) (hs : s.Small b) :
    (w.launch g K s).Small (headSize b K) ∧ (w.headBranch g K s).Small (headSize b K) := by
  let J := b+(10*K+16)
  have h : 10*K+16 ≤ J := Nat.le_add_left _ _
  have v : b ≤ J := Nat.le_add_right _ _
  have sb := hs.mono v
  have row : (w.headFront g K s).Small (pcost J) :=
    head_height _ _ _ _ _ h sb.1 sb.2.1 sb.2.2.2.2.1 ((t w.c).mono v)
  have upper : J ≤ mcost J := by unfold mcost pcost; omega
  have sc := sb.mono upper
  have last : (w.headRear g K s).Small (pcost (mcost J)) :=
    head_height _ _ _ _ _ (h.trans upper) sc.2.2.1 sc.2.2.2.1 sc.2.2.2.2.2.2.2 (small_point row)
  have u₁ : mcost J ≤ headSize b K := by unfold headSize J mcost pcost; omega
  have u₂ : pcost J ≤ headSize b K := by unfold headSize J mcost pcost; omega
  have u₃ : pcost (mcost J) ≤ headSize b K := by unfold headSize J mcost pcost; omega
  have su := sc.mono u₁
  have small (a b c : α) := (unit_small (g a) (g b) (g c) K).mono (h.trans (upper.trans u₁))
  have m := (small_point row).mono u₁
  have l := small_point last
  have tie := last.2.2.1.mono u₃
  exact ⟨⟨m,su.1,l,su.2.2.1,small _ _ _,tie,su.2.2.2.2.2.1,small _ _ _⟩,
    ⟨su.2.1,m,su.2.2.2.1,l,row.1.1.mono u₂,su.2.2.2.2.2.2.1,tie,last.1.1.mono u₃⟩⟩

def chainSize (b K n : ℕ) :=
  let m := shotSize b K
  let j := 3*b+n*charge m
  j+(3*b+n*charge (j+m))+(10*K+16)

theorem fold_main (K : ℕ) {n : ℕ} (ws : List (Window α)) (len : ws.length ≤ n)
    (t : ∀ i, Bound b (g i)) (hs : s.Small b) :
    Bound (chainSize b K n) (fold g K s ws).a ∧ Bound (chainSize b K n) (fold g K s ws).c := by
  have v := long_chain g K s ws t hs
  let m := shotSize b K
  have x := Nat.mul_le_mul_right (charge m) len
  have y := Nat.mul_le_mul len (show charge (3*b+ws.length*charge m+m) ≤ charge (3*b+n*charge m+m) by
    unfold charge at *; omega)
  unfold m at x y
  exact ⟨v.1.mono (by simp only [chainSize]; omega),v.2.mono (by simp only [chainSize]; omega)⟩

theorem fold_size (K : ℕ) {n : ℕ} (ws : List (Window α)) (len : ws.length ≤ n)
    (t : ∀ i, Bound b (g i)) (hs : s.Small b) : (fold g K s ws).Small (chainSize b K n) := by
  have sm (a b' x : α) := (unit_small (g a) (g b') (g x) K).mono
    (show 10*K+16 ≤ chainSize b K n by simp only [chainSize]; omega)
  induction ws using List.reverseRecOn with
  | nil => exact hs.mono (by simp only [chainSize]; omega)
  | append_singleton l w ih =>
    have u := ih (by simp only [List.length_append,List.length_singleton] at len; omega)
    have v := fold_main K (l++[w]) len t hs
    rw [fold,List.foldl_append,List.foldl_cons,List.foldl_nil] at v ⊢
    exact ⟨v.1,u.1,v.2,u.2.2.1,sm _ _ _,sm _ _ _,u.2.2.2.2.2.1,sm _ _ _⟩

theorem branch_size (K : ℕ) {n : ℕ} (ws : List (Window α)) (w : Window α)
    (len : ws.length+1 ≤ n) (t : ∀ i, Bound b (g i)) (hs : s.Small b) :
    (w.branch g K (fold g K s ws)).Small (chainSize b K n) := by
  have u := fold_size K ws (n:=n) (by omega) t hs
  have v := fold_size K (ws++[w]) (n:=n) (by simpa using len) t hs
  rw [fold,List.foldl_append,List.foldl_cons,List.foldl_nil] at v
  have sm (a b' x : α) := (unit_small (g a) (g b') (g x) K).mono
    (show 10*K+16 ≤ chainSize b K n by simp only [chainSize]; omega)
  exact ⟨u.2.1,v.1,u.2.2.2.1,v.2.2.1,sm _ _ _,u.2.2.2.2.2.2.1,v.2.2.2.2.2.1,sm _ _ _⟩

theorem launch_size (K : ℕ) (w : Window α) (ws : List (Window α))
    (t : ∀ i, Bound b (g i)) (hs : s.Small b) :
    (fold g K (w.launch g K s) ws).Small (chainSize (headSize b K) K ws.length) := by
  have l : b ≤ headSize b K := by unfold headSize mcost pcost; omega
  exact fold_size K ws le_rfl (fun i => (t i).mono l) (first_size w K t hs).1

#print axioms launch_size
#print axioms branch_size
end SaddleMount.TrianglePair.Wing
