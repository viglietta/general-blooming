import SolverNestedState

namespace Bridge.Workspace.Descent.Network.Frame
open Complexity SourceSpace
open scoped Classical
noncomputable section
variable {X : Type} {G : Network X} (q : G.Frame)

def extend (b : Bool) (h : 0 < q.wait) : G.Frame :=
  ⟨q.x,q.a,q.b,q.depth,q.word ++ [b],q.depth_le,by
    simp only [List.length_append,List.length_cons,List.length_nil]
    unfold wait width at h
    omega⟩

def half (b : Bool) : G.Frame :=
  ⟨q.x,if b then q.fill [] else q.a,if b then q.b else q.fill [],
    q.depth-1,[],(Nat.sub_le _ _).trans q.depth_le,Nat.zero_le _⟩

def child (b : Bool) : G.Frame :=
  if G.rank q.x = 0 then q
  else if q.depth = 0 then G.init (G.call q.x q.a q.b)
  else if h : 0 < q.wait then q.extend b h else q.half b

def gate (a b : Bool) : Bool :=
  if G.rank q.x = 0 then G.value q.x
  else if q.depth = 0 then decide (q.a = q.b) || a
  else if 0 < q.wait then a || b else a && b

theorem extend_wait (b : Bool) (h : 0 < q.wait) :
    (q.extend b h).wait + 1 = q.wait := by
  unfold wait width at *
  simp only [extend,List.length_append,List.length_cons,List.length_nil]
  omega

theorem extend_spec (d : ℕ) (b : Bool) (h : 0 < q.wait) (w : Word) :
    (q.extend b h).succeeds d ((q.extend b h).fill w) ↔ q.succeeds d (q.fill (b::w)) := by
  simp only [succeeds,fill,width,extend,List.append_assoc,List.cons_append,List.nil_append]

theorem viable_step (d : ℕ) (h : 0 < q.wait) :
    q.viable d ↔ (q.extend false h).viable d ∨ (q.extend true h).viable d := by
  constructor
  · rintro ⟨w,hw,e⟩
    cases w with
    | nil => rw [List.length_nil] at hw; omega
    | cons b w =>
      have yes : (q.extend b h).viable d := by
        rw [List.length_cons] at hw
        exact ⟨w,Nat.add_right_cancel (hw.trans (q.extend_wait b h).symm),
          (q.extend_spec d b h w).mpr e⟩
      cases b
      · exact Or.inl yes
      · exact Or.inr yes
  · have lift (b : Bool) : (q.extend b h).viable d → q.viable d := by
      rintro ⟨w,hw,e⟩
      exact ⟨b::w,by rw [List.length_cons,hw,q.extend_wait],(q.extend_spec d b h w).mp e⟩
    exact fun e => e.elim (lift false) (lift true)

theorem viable_done (d : ℕ) (h : ¬0 < q.wait) :
    q.viable d ↔ q.succeeds d (q.fill []) := by
  constructor
  · rintro ⟨w,hw,e⟩
    have z : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    rwa [z] at e
  · exact fun e => ⟨[],by simp [show q.wait = 0 by omega],e⟩

theorem rule : q.gate (q.child false).result (q.child true).result = q.result := by
  by_cases leaf : G.rank q.x = 0
  · simp only [gate,leaf,ite_true,result]
  by_cases last : q.depth = 0
  · simp only [gate,child,ite_eq_right leaf,ite_eq_left last]
    rw [G.init_result,result,ite_eq_right leaf,ite_eq_left last]
    rfl
  by_cases extra : 0 < q.wait
  · have ex (b) : (q.extend b extra).result =
        decide ((q.extend b extra).viable (q.depth-1)) := by
      unfold result
      split
      · rename_i h
        exact (leaf h).elim
      split
      · rename_i h
        exact (last h).elim
      rfl
    simp only [gate,child,ite_eq_right leaf,ite_eq_right last,ite_eq_left extra,
      dite_eq_left extra,ex]
    rw [result,ite_eq_right leaf,ite_eq_right last,Bool.eq_iff_iff,
      Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,q.viable_step _ extra]
  · simp only [gate,child,ite_eq_right leaf,ite_eq_right last,ite_eq_right extra,dite_eq_right extra]
    have half_result (b : Bool) := (q.half b).reset rfl (Nat.pos_of_ne_zero leaf)
    rw [half_result,half_result,result,ite_eq_right leaf,ite_eq_right last,
      Bool.eq_iff_iff,Bool.and_eq_true_iff,decide_eq_true_eq,q.viable_done _ extra]
    rfl

#print axioms rule
end
end Bridge.Workspace.Descent.Network.Frame
