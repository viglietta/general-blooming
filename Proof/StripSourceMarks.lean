import StripSourceFill

namespace SaddleMount.Strip.Source.Order
open FreeNet.Distributed FreeNet.Distributed.DividerTree FreeNet.Distributed.Twelve
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 240000

def reserve (right : Bool) (m : ℕ) := 10*m+(if right then 31 else 14)
def divider (right : Bool) (m i : ℕ) := right.toNat+2*i+min (reserve right m) (2*i)
def terminal (right : Bool) (m : ℕ) := 20*m+(if right then 64 else 46)

noncomputable section
variable {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I)

def reorder : Scheme I := { Z with
  D := { Z.D with leftMid := fill Z.D.leftMid, rightMid := fill Z.D.rightMid } }

theorem spares {B H : Type} [Fintype B] [Fintype H] {q : ℕ} (e : Seed q H ↪ B) :
    Fintype.card H + q*2 + Fintype.card (Spare e) = Fintype.card B := by
  simpa only [Seed,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_congr (arrange e)

theorem row_spare : Fintype.card (Spare (leftSeed Z.P Z.D.leftHub Z.D.fresh)) =
    reserve false (Twelve.size I) := by
  have h := spares (leftSeed Z.P Z.D.leftHub Z.D.fresh)
  change Fintype.card Unit + groups I*2 + Fintype.card _ = Fintype.card (Row I) at h
  have q : Fintype.card (Row I) = 5*budget I+47 := (counts I).1
  rw [q,Fintype.card_unit] at h
  have eq (m v : ℕ) (e : 1+(5*m+16)*2+v = 5*(4*m)+47) : v = 10*m+14 := by omega
  exact eq (Twelve.size I) _ h

theorem col_spare : Fintype.card (Spare (rightSeed Z.P)) =
    reserve true (Twelve.size I) := by
  have h := spares (rightSeed Z.P)
  change Fintype.card Bool + groups I*2 + Fintype.card _ = Fintype.card (Col I) at h
  have q : Fintype.card (Col I) = 5*budget I+65 := (counts I).2
  rw [q,Fintype.card_bool] at h
  have eq (m v : ℕ) (e : 2+(5*m+16)*2+v = 5*(4*m)+65) : v = 10*m+31 := by omega
  exact eq (Twelve.size I) _ h

theorem position {q : ℕ} {B H : Type} [Fintype B] [Fintype H] [FreeNet.SerialTag B]
    (e : Seed q H ↪ B) (u : Spare e ↪ Fin q × Fin 2) (o : H → Bool)
    (side : Bool) (i : Fin q) {k : B → ℕ} {x : B} (inj : Function.Injective k)
    (hx : k x = 4*(2*i.val+1+side.toNat)) (funEq : k = key e (fill u) o side) :
    place k x = Fintype.card H + 2*i.val + min (Fintype.card (Spare e)) (2*i.val)+1 := by
  rw [below _ inj]
  simp_rw [hx,funEq]
  exact congrArg (· + 1) (key_count e u o side i)

theorem row_mark (i : Fin (groups I)) :
    (reorder Z).rowMark i = divider false (Twelve.size I) i.val := by
  let P := reorder Z
  have e : P.rowNum (P.rowFirst i) =
      Fintype.card Unit + 2*i.val + min (reserve false (Twelve.size I)) (2*i.val)+1 := by
    rw [←row_spare Z]
    refine position _ Z.D.leftMid (fun _ => false) false i P.row_inj (P.row_key i) ?_
    funext x
    simp only [P,Scheme.rowKey,Scheme.priority,Assignment.mount,Assignment.position,Sum.elim_inl,reorder,key]
  change P.rowNum (P.rowFirst i)-2 = 0+2*i.val+min (reserve false (Twelve.size I)) (2*i.val)
  rw [e,Fintype.card_unit]
  omega

theorem col_mark (i : Fin (groups I)) :
    (reorder Z).colMark i = divider true (Twelve.size I) i.val := by
  let P := reorder Z
  have e : P.colNum (P.colFirst i) =
      Fintype.card Bool + 2*i.val + min (reserve true (Twelve.size I)) (2*i.val)+1 := by
    rw [←col_spare Z]
    refine position _ Z.D.rightMid id true i P.col_inj
      ((P.col_key i).trans (by simp only [Bool.toNat_true]; omega)) ?_
    funext x
    simp only [P,Scheme.colKey,Scheme.priority,Assignment.mount,Assignment.position,Sum.elim_inr,reorder,key]
  change P.colNum (P.colFirst i)-2 = 1+2*i.val+min (reserve true (Twelve.size I)) (2*i.val)
  rw [e,Fintype.card_bool]
  omega

theorem last_row (I : SingleCut.Instance n) :
    (explicit_scale I).leftChain.n = terminal false (Twelve.size I) := by
  have q : Fintype.card (Row I) = 5*budget I+47 := (counts I).1
  change Fintype.card (Row I)-1 = 20*Twelve.size I+46
  rw [q,budget]
  omega

theorem last_col (I : SingleCut.Instance n) :
    (explicit_scale I).rightChain.n = terminal true (Twelve.size I) := by
  have q : Fintype.card (Col I) = 5*budget I+65 := (counts I).2
  change Fintype.card (Col I)-1 = 20*Twelve.size I+64
  rw [q,budget]
  omega

theorem canonical (I : SingleCut.Instance n) :
    reorder (ShellScale.Schedule.build I) = ShellScale.Schedule.build I := rfl

#print axioms canonical
#print axioms row_mark
#print axioms col_mark
end
end SaddleMount.Strip.Source.Order
