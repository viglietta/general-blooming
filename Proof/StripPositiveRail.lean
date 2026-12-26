import StripPositivePin
import StripPositiveSeed

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip (value Weld)
open Socket (head_same interval_mul)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {i q : Tile J}

theorem unhinged {f : Fin (sideCount J i)} (h : Hinge J i f.val q) :
    Free J i (back f).val ∧ Free J i (step f).val := by
  constructor
  · intro w e
    have k := separate e
    rw [←step_val,step_back] at k
    exact k q h
  rw [step_val]
  exact separate h

theorem rail_factor {t : DividerTree.Support (groups J)} (k v : Fin (sideCount J (.inl t)))
    {a : Plane} (w : dot (datum J).1 a.1 = 0)
    (u : value (label J (.inl t) k.val) a = 0)
    (r : value (label J (.inl t) (step k).val) a = 0)
    (y : value (label J (.inl t) v.val) a < 0) :
    ∃ z : ℚ, 0 < z ∧ rimRaw J (.inl t) k.val = z • a := by
  have ne : a.1 ≠ 0 := by
    intro h
    simp [value,dot,h] at u y
    exact y.ne u.symm
  rw [←next_step] at r
  have q := signed_edge J (.inl t) k.isLt v.isLt u r y
  obtain ⟨h1,_,h2,ij,_,_,ik,jk⟩ := around (sizes J (.inl t)).1 k.isLt
  have T := base_turn J t k.isLt h1 h2 ij ik jk
  exact neighboring ne w u r (q.2.2 _ h2 ik jk).le T

theorem band_rail (j : ℕ) {t : DividerTree.Support (groups J)}
    (k v : Fin (sideCount J (.inl t))) (g : Free J (.inl t) k.val)
    {a : Plane} (w : dot (datum J).1 a.1 = 0)
    (u : value (label J (.inl t) k.val) a = 0)
    (r : value (label J (.inl t) (step k).val) a = 0)
    (y : value (label J (.inl t) v.val) a < 0) :
    walls J j (.inl t) k = band J j t a := by
  obtain ⟨z,h,e⟩ := rail_factor k v w u r y
  rw [walls,free_read _ g]
  change band J j t (rimRaw J (.inl t) k.val) = _
  rw [e,band,localBand,offsetSide,head_same J h.ne',interval_mul h]
  rfl

#print axioms band_rail
end PairedInteger.Strip.Topology
