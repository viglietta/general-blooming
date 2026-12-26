import SourceSpaceControl

namespace Bridge.SourceSpace
open Complexity SingleCut GateInit Emit ConvexUnfolding SectionE.RegisteredPairMaps
open TargetRuntime.BinaryArithmetic

variable {m : Nat}

theorem field_top (m : Nat) :
    Controller.field (m+1) (2^m) = List.replicate m false ++ [true] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Controller.field,Nat.pow_succ,show (2^m*2)%2 = 0 by omega,
      show 2^m*2/2 = 2^m by omega,ih,List.replicate_succ]
    rfl

theorem field_pred (i : Nat) (h : i+1 ≤ 2^m) :
    pred (Controller.field (m+1) (i+1)) = Controller.field (m+1) i := by
  have lt : i+1 < 2^(m+1) := by
    rw [Nat.pow_succ]
    omega
  rw [pred,Controller.length_field,← GateInit.conv,Controller.value_field _ _ lt]
  rfl

theorem field_nonzero (i : Nat) (h : i+1 ≤ 2^m) : zero (Controller.field (m+1) (i+1)) = false := by
  rw [zero,decide_eq_false_iff_not,Controller.length_field,← field_zero]
  intro e
  have lt : i+1 < 2^(m+1) := by rw [Nat.pow_succ]; omega
  have v := congrArg Controller.value e
  rw [Controller.value_field _ _ lt,Controller.value_field _ _ (Nat.two_pow_pos _)] at v
  contradiction

theorem field_mid (i : Nat) :
    (Controller.field (m+1) i).take m = Controller.field m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [Controller.field,List.take_succ_cons,ih]
    rfl

def stack : List (Space.Frame (Bits m)) → Word
  | [] => []
  | f::ks => f.second :: pending (Controller.field (m+1) f.i) (ones f.d) f.a.val f.b.val (stack ks)

def program (task : Space.Task (Bits m)) (ks : List (Space.Frame (Bits m))) : Word :=
  match task with
  | .run d a b => run (ones d) a.val b.val (stack ks)
  | .more d i a b => more (Controller.field (m+1) i) (ones d) a.val b.val (stack ks)
  | .done b => done b (stack ks)

def code (w : Word) (s : Space.State (Bits m)) := packet w (program s.1 s.2)
def transition (w : Word) (s : Space.State (Bits m)) := Space.next (adj w) (decode m) m s

theorem stack_step (w : Word) (s : Space.State (Bits m)) (h : Space.Good m s)
    (notdone : ∀ b, s ≠ (.done b,[])) : cycle (code w s) = code w (transition w s) := by
  rcases s with ⟨t,ks⟩
  cases t with
  | run d a b =>
    cases d with
    | zero =>
      have ee : decide (a.val = b.val) = decide (a = b) := by
        rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
        exact ⟨Subtype.ext,congrArg Subtype.val⟩
      simp [code,cycle,packet,program,transition,Space.next,run,down,ones,ee,adj]
    | succ d =>
      have t : top a.val = Controller.field (m+1) (2^m) := by
        rw [top,a.property,field_top]
      simp [code,cycle,packet,program,transition,Space.next,run,down,ones,List.replicate_succ,t]
  | more d i a b =>
    have lim : i ≤ 2^m := h.2
    cases i with
    | zero =>
      have z : zero (Controller.field (m+1) 0) = true := by simp [zero,field_zero]
      simp [code,cycle,packet,program,transition,Space.next,more,pending,loop,z]
    | succ i =>
      have z := field_nonzero i lim
      have e := field_pred i lim
      have mid : midpoint (Controller.field (m+1) i) a.val = (decode m i).val := by
        rw [midpoint,a.property,field_mid]; rfl
      simp [code,cycle,packet,program,transition,Space.next,more,pending,loop,z,e,mid,stack]
  | done v =>
    cases ks with
    | nil => exact (notdone v rfl).elim
    | cons f ks =>
      rcases f with ⟨j,d,i,a,b⟩
      have mid : midpoint (Controller.field (m+1) i) b.val = (decode m i).val := by
        rw [midpoint,b.property,field_mid]; rfl
      cases v <;> cases j <;>
        simp [code,cycle,packet,program,transition,Space.next,more,pending,up,mid,stack,done]

theorem finish_step (w : Word) (v : Bool) :
    cycle (code (m := m) w (.done v,[])) = [true,v] := by
  simp [code,cycle,packet,program,done,stack]

theorem initial_code (w : Word) :
    boot w = code w (.run (width w) (init w) (goal w),[]) := rfl

end Bridge.SourceSpace
