import SolverShellShiftMiddle

noncomputable section
namespace FreeNet.SerialTag
open Distributed.DividerTree
open scoped Classical
set_option maxHeartbeats 350000

variable {q : ℕ} {H A : Type} [Fintype H] [Fintype A] [SerialTag A]
    (e : Seed q H ↪ A)

def taken (x : A) : ℕ := ∑ i, if tag (e i) < tag x then 1 else 0

def marked (f : Seed q H → ℕ) (x : A) : ℕ :=
  ∑ i, if tag (e i) = tag x then f i + 1 else 0

omit [Fintype A] in
theorem marked_seed (f : Seed q H → ℕ) (i : Seed q H) :
    marked e f (e i) = f i + 1 := by
  simp [marked,inj.eq_iff,e.injective.eq_iff]

omit [Fintype A] in
theorem marked_spare (f : Seed q H → ℕ) (x : Spare e) :
    marked e f x.val = 0 := by
  have no (i) : tag (e i) ≠ tag x.val := fun t => x.property ⟨i,inj t⟩
  simp [marked,no]

private theorem as_sum (x : A) :
    (rank x).val = ∑ y : A, if tag y < tag x then 1 else 0 := by
  change (Finset.univ.filter (fun y => tag y < tag x)).card = _
  simp only [Finset.card_filter]

theorem spare_rank (x : Spare e) :
    (rank x).val = (rank x.val).val - taken e x.val := by
  rw [as_sum (A:=A),← Equiv.sum_comp (arrange e),Fintype.sum_sum_type,as_sum (A:=Spare e)]
  change (∑ y : Spare e, if tag y < tag x then 1 else 0) =
    taken e x.val + (∑ y : Spare e, if tag y < tag x then 1 else 0) - taken e x.val
  omega

def read (f : Seed q H → ℕ) (x : A) (fallback : ℕ → ℕ) :=
  if marked e f x = 0 then fallback ((rank x).val - taken e x) else marked e f x - 1

theorem read_seed (f : Seed q H → ℕ) (i : Seed q H) (fallback : ℕ → ℕ) :
    read e f (e i) fallback = f i := by
  simp [read,marked_seed]

theorem read_spare (f : Seed q H → ℕ) (x : Spare e) (fallback : ℕ → ℕ) :
    read e f x.val fallback = fallback (rank x).val := by
  simp only [read,marked_spare,ite_true,spare_rank]

variable (cap : Fintype.card A ≤ Fintype.card H + 4*q) (side : Bool) (hub : H → Bool)

def phaseTag (side : Bool) (i : Seed q H) := Distributed.DividerTree.phase (anchors side i)
def posTag (hub : H → Bool) (i : Seed q H) :=
  extremity 2 (Sum.elim hub Prod.snd i)

theorem phase_read (x : A) :
    Distributed.DividerTree.phase (home e side (middle e cap) x) =
      read e (phaseTag side) x (fun n => 2*(n/2)+1+side.toNat) := by
  obtain ⟨i|i,rfl⟩ := (arrange e).surjective x
  · rw [arrange_seed,home_seed,read_seed]
    rfl
  · exact (phase_spare e cap i side).trans
      (read_spare e (phaseTag side) i (fun n => 2*(n/2)+1+side.toNat)).symm

theorem pos_read (x : A) :
    Distributed.DividerTree.rank e (middle e cap) hub x =
      read e (posTag hub) x (fun n => n%2+1) := by
  obtain ⟨(i|i)|i,rfl⟩ := (arrange e).surjective x
  · rw [arrange_seed,rank_hub,read_seed]
    rfl
  · rw [arrange_seed,read_seed]
    exact rank_end _ _ _ i.1 i.2
  · exact (position_spare e cap i hub).trans
      (read_spare e (posTag hub) i (fun n => n%2+1)).symm

#print axioms spare_rank
#print axioms phase_read
#print axioms pos_read
end FreeNet.SerialTag
