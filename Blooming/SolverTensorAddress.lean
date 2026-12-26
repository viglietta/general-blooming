import SolverPolarDefs

namespace Bridge.Workspace.Polar
open Finset Radix Rewrite
noncomputable section

abbrev Cube := ℕ → ℕ → ℕ → ℤ

def cells (k d B : ℕ) := (B+1)^k * d^k
def place (k d B : ℕ) (p e : ℕ → ℕ) := pack (B+1) k p * d^k + pack d k e
def params (k d B u : ℕ) := digits B (u / d^k)
def coords (d u : ℕ) := get d u

def inc (p : ℕ → ℕ) (i j : ℕ) := if j = i then p j+1 else p j
def setExp (e : ℕ → ℕ) (i l j : ℕ) := if j = i then l else e j

def nextCell (k d B u i l : ℕ) :=
  place k d B (inc (params k d B u) i) (setExp (coords d u) i l)

def headCell (k d M N u : ℕ) :=
  place k d (M+N) (digits M u) (fun _ => 0)

def links (k d B : ℕ) (W : Cube) (u v : ℕ) :=
  ∑ i ∈ range k, ∑ j ∈ range d,
    if nextCell k d B u i j = v then W i (coords d u i) j else 0

def room (k d B u n : ℕ) := ∀ j < k, params k d B u j + n ≤ B

def mon (k : ℕ) (x : ℕ → ℝ) (e : ℕ → ℕ) := ∏ i ∈ range k, x i ^ e i
def val (k d B : ℕ) (T x : ℕ → ℝ) (u : ℕ) :=
  mon k T (params k d B u) * mon k x (coords d u)

variable {k d B n u i j : ℕ} {p e : ℕ → ℕ}

theorem location (hd : 0 < d) (hp : ∀ j < k, p j ≤ B) (he : ∀ j < k, e j < d) :
    let a := place k d B p e
    a < cells k d B ∧ ∀ j < k, params k d B a j = p j ∧ coords d a j = e j := by
  have pp : ∀ j < k, p j < B+1 := fun j hj => Nat.lt_succ_of_le (hp j hj)
  dsimp only [place,params,digits,coords,cells]
  rw [div_add_pack d k e hd he]
  exact ⟨add_pack_lt d k e hd he (pack_lt _ _ _ (Nat.succ_pos _) pp),
    fun j hj => ⟨get_pack _ _ _ (Nat.succ_pos _) pp _ hj,get_add_pack _ _ _ hd he _ _ hj⟩⟩

theorem fits (hd : 0 < d) (h : room k d B u (n+1)) (i : ℕ) (hj : j < d) :
    let a := nextCell k d B u i j
    a < cells k d B ∧ room k d B a n ∧ ∀ l < k,
      params k d B a l = inc (params k d B u) i l ∧
      coords d a l = setExp (coords d u) i j l := by
  have b (l) (hl : l < k) : inc (params k d B u) i l + n ≤ B := by
    have := h l hl
    unfold inc
    split <;> omega
  have f (l) (_ : l < k) : setExp (coords d u) i j l < d := by
    unfold setExp
    split
    · exact hj
    · exact Nat.mod_lt _ hd
  obtain ⟨a,g⟩ := location hd (fun l hl => (Nat.le_add_right _ n).trans (b l hl)) f
  unfold nextCell
  exact ⟨a,fun l hl => by rw [(g l hl).1]; exact b l hl,g⟩

theorem seed (hd : 0 < d) (k M N u : ℕ) (T x : ℕ → ℝ) :
    let a := headCell k d M N u
    a < cells k d (M+N) ∧ room k d (M+N) a N ∧
      val k d (M+N) T x a = mon k T (digits M u) := by
  have b (j) : digits M u j ≤ M := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  obtain ⟨a,g⟩ := location (k:=k) (B:=M+N) (p:=digits M u) (e:=fun _ => 0)
    hd (fun j _ => (b j).trans (Nat.le_add_right _ _)) (fun _ _ => hd)
  unfold headCell
  refine ⟨a,fun j hj => ?_,?_⟩
  · rw [(g j hj).1]
    exact Nat.add_le_add_right (b j) _
  · unfold val mon
    rw [prod_eq_one (f:=fun i => x i ^ coords d _ i)
      (fun j hj => by rw [(g j (mem_range.mp hj)).2,pow_zero]),mul_one]
    exact prod_congr rfl fun j hj => by rw [(g j (mem_range.mp hj)).1]

#print axioms fits
#print axioms seed
end
end Bridge.Workspace.Polar
