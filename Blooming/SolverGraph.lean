import SolverRepeat
import SolverProduct
import SolverChain

namespace Bridge.Succinct
open Complexity SingleCut GateInit Emit ConvexUnfolding SectionE.RegisteredPairMaps
open SourceSpace

abbrev Edge := Word → Word → Word → Bool
def ask (edge : Edge) (w : Word) :=
  [edge (firstWord w) (firstWord (secondWord w)) (secondWord (secondWord w))]
def Admissible (edge : Edge) := Workspace.Space id (ask edge)
def query (p : Word) :=
  let q := (secondWord p).tail.tail
  pairWords (firstWord p) (pairWords (firstWord (secondWord q))
    (firstWord (secondWord (secondWord q))))
def leaf (v : Bool) (q : Word) :=
  let d := firstWord q
  let a := firstWord (secondWord q)
  let b := firstWord (secondWord (secondWord q))
  let s := secondWord (secondWord (secondWord q))
  if decide (d = []) then done (decide (a = b) || v) s
  else more (top a) d.tail a b s

def action (p : Word) (v : Bool) :=
  let w := firstWord p
  let z := secondWord p
  if z.headD false then
    if decide (z.tail.tail = []) then [true,z.tail.headD false]
    else packet w (up z.tail)
  else packet w (if z.tail.headD false then loop z.tail.tail else leaf v z.tail.tail)

def drive (edge : Edge) (p : Word) := action p ((ask edge (query p)).headD false)

theorem query_poly : PolyTime query := by
  have q := tail_poly (tail_poly secondWord_polyTime)
  exact pair_poly firstWord_polyTime (pair_poly (fp (sp q)) (fp (sp (sp q))))
theorem leaf_poly {u : Word → Bool} {g : Word → Word}
    (v : PolyTime (fun w => [u w])) (hg : PolyTime g) :
    PolyTime (fun w => leaf (u w) (g w)) := by
  have d := fp hg
  have a := fp (sp hg)
  have b := fp (sp (sp hg))
  have s := sp (sp (sp hg))
  exact branch (eq_poly d (const_poly []))
    (done_poly (either (eq_poly a b) v) s)
    (more_poly (top_poly a) (tail_poly d) a b s)

def act (w : Word) := action (firstWord w) ((secondWord w).headD false)
theorem act_poly : PolyTime act := by
  have w := fp firstWord_polyTime
  have z := sp firstWord_polyTime
  have t := tail_poly z
  have u := tail_poly t
  exact cond_poly z (branch (eq_poly u (const_poly []))
    (cat_poly (const_poly [true]) (head_poly t)) (packet_poly w (up_poly t)))
    (packet_poly w (cond_poly t (loop_poly u) (leaf_poly (head_poly secondWord_polyTime) u)))

theorem drive_space {edge : Edge} (h : Admissible edge) : Workspace.Space id (drive edge) := by
  have u : Workspace.Space id query := Workspace.Space.poly query_poly
  have a := Workspace.Space.lift h query u
  apply (((Workspace.Space.id id).pair a).map act_poly).change
  intro x
  simp only [act,id,firstWord_pair,secondWord_pair,drive]

variable {m : ℕ}
def state (w : Word) (s : Space.State (Bits m)) := pairWords w (program s.1 s.2)
def near (edge : Edge) (w : Word) (a b : Bits m) := edge w a.val b.val
def move (edge : Edge) (w : Word) (s : Space.State (Bits m)) :=
  Space.next (near edge w) (decode m) m s

variable (edge : Edge)
theorem stack_step (w : Word) (s : Space.State (Bits m)) (h : Space.Good m s)
    (notdone : ∀ b, s ≠ (.done b,[])) : drive edge (state w s) = SourceSpace.code w (move edge w s) := by
  rcases s with ⟨t,ks⟩
  cases t with
  | run d a b =>
    cases d with
    | zero =>
      have ee : decide (a.val = b.val) = decide (a = b) := by
        rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
        exact ⟨Subtype.ext,congrArg Subtype.val⟩
      simp [state,drive,action,SourceSpace.code,packet,program,move,Space.next,SourceSpace.run,ask,query,leaf,ones,ee,near]
    | succ d =>
      have t : top a.val = Controller.field (m+1) (2^m) := by
        rw [top,a.property,field_top]
      simp [state,drive,action,SourceSpace.code,packet,program,move,Space.next,SourceSpace.run,leaf,ones,List.replicate_succ,t]
  | more d i a b =>
    have lim : i ≤ 2^m := h.2
    cases i with
    | zero =>
      have z : zero (Controller.field (m+1) 0) = true := by simp [zero,field_zero]
      simp [state,drive,action,SourceSpace.code,packet,program,move,Space.next,more,pending,loop,z]
    | succ i =>
      have z := field_nonzero i lim
      have e := field_pred i lim
      have mid : midpoint (Controller.field (m+1) i) a.val = (decode m i).val := by
        rw [SourceSpace.midpoint,a.property,field_mid]; rfl
      simp [state,drive,action,SourceSpace.code,packet,program,move,Space.next,more,pending,loop,z,e,mid,stack]
  | done v =>
    cases ks with
    | nil => exact (notdone v rfl).elim
    | cons f ks =>
      rcases f with ⟨j,d,i,a,b⟩
      have mid : midpoint (Controller.field (m+1) i) b.val = (decode m i).val := by
        rw [SourceSpace.midpoint,b.property,field_mid]; rfl
      cases v <;> cases j <;>
        simp [state,drive,action,SourceSpace.code,packet,program,move,Space.next,more,pending,up,mid,stack,done]

theorem finish_step (w : Word) (v : Bool) :
    drive edge (state (m := m) w (.done v,[])) = [true,v] := by
  simp [state,drive,action,program,done,stack]

#print axioms stack_step
#print axioms drive_space
end Bridge.Succinct
