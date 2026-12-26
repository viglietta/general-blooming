import DistributedBoxes

noncomputable section
namespace FreeNet.Distributed
open Relation
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]

def finishAt (E V : Type) [Fintype E] [Fintype V] := 2 * last E V + 5

def stageL : L (X E V) → ℕ
  | .x (.inl _) => finishAt E V
  | .x (.inr (k,_)) => 2*k.val+3
  | .s | .t => 1
  | .u | .v | .w => finishAt E V

def stageR : R (Y E V) → ℕ
  | .b (.inl _) => finishAt E V + 1
  | .b (.inr (k,_)) => 2*k.val+4
  | .g => 0
  | .p | .q => 2

variable (G : Network E V) (j₀ : V) (key : E)

theorem clearance (hs : ∀ j, (G.gate j).simple) (p : Room E V)
    (hl : ∀ i, -2 ≤ readL p i ∧ readL p i ≤ 5)
    (hr : ∀ j, -2 ≤ readR p j ∧ readR p j ≤ 5)
    (lr : ∀ i j, stageL i < stageR j → readR p j ≤ 2 ∨ readL p i = 5)
    (rl : ∀ i j, stageR j < stageL i → readL p i ≤ 2 ∨ readR p j = 5)
    (door : p.2 .g ≤ 2 ∨ 2 ≤ bits p key)
    (ok : ∀ j, (G.gate j).tests (fun i => 2 ≤ G.score (bits p) j i ∨ bits p i = 5)
      (1/2) (p.1.2 (.inl j))) : p ∈ clear G j₀ key := by
  have left (l : L (X E V)) : |readL p l| ≤ 5 := abs_le.mpr ⟨by linarith [(hl l).1],(hl l).2⟩
  have right (r : R (Y E V)) : |readR p r| ≤ 5 := abs_le.mpr ⟨by linarith [(hr r).1],(hr r).2⟩
  refine ⟨⟨fun i => left (.x i),fun j => right (.b j),?_⟩,?_⟩
  · intro k; cases k
    · exact left .s
    · exact left .t
    · exact left .u
    · exact left .v
    · exact left .w
    · exact right .g
    · exact right .p
    · exact right .q
  intro z hz
  have dx (l : L (X E V)) : |readL p l - readL z l| ≤ 1/2 := by
    cases l <;> first | exact hz.1 _ | exact hz.2.2 _
  have dy (r : R (Y E V)) : |readR p r - readR z r| ≤ 1/2 := by
    cases r <;> first | exact hz.2.1 _ | exact hz.2.2 _
  have lt (l : L (X E V)) (r : R (Y E V)) (le : stageR r < stageL l) :
      miss (some (top,full)) (readL z l) (readR z r) :=
    box_top.mpr ((show guarded (readL p l) (readR p r) from
      ⟨(hl l).1,(hl l).2,rl l r le⟩).walls (c:=0) (dx l) (dy r)).1
  have rt (l : L (X E V)) (r : R (Y E V)) (le : stageL l < stageR r) :
      miss (some (full,top)) (readL z l) (readR z r) :=
    box_rtop.mpr ((show guarded (readR p r) (readL p l) from
      ⟨(hr r).1,(hr r).2,lr l r le⟩).walls (c:=0) (dy r) (dx l)).1
  have lb (l : L (X E V)) (r : R (Y E V)) :
      miss (some (bot,full)) (readL z l) (readR z r) :=
    box_bot.mpr (fun e => by linarith [(hl l).1,(abs_le.mp (dx l)).2])
  have rb (l : L (X E V)) (r : R (Y E V)) :
      miss (some (full,bot)) (readL z l) (readR z r) :=
    box_rbot.mpr (fun e => by linarith [(hr r).1,(abs_le.mp (dy r)).2])
  have wl (l : L (X E V)) (r : R (Y E V)) (b : Bool) (le : stageR r < stageL l) :
      miss (some (wall b,full)) (readL z l) (readR z r) := by
    cases b; exact lt l r le; exact lb l r
  have wr (l : L (X E V)) (r : R (Y E V)) (b : Bool) (le : stageL l < stageR r) :
      miss (some (full,wall b)) (readL z l) (readR z r) := by
    cases b; exact rt l r le; exact rb l r
  rintro ((i|⟨k,c⟩)|_|_|_|_|_) ((j|⟨l,d⟩)|_|_|_)
  · apply (ordinary G j₀ key z j (hs j)).mpr _ i
    intro _
    refine Gate.mono (Gate.shrink (ok j) (hz.2.1 _)) ?_
    intro a ha hb
    have h : |bits p a - bits z a| ≤ 1/2 := hz.1 _
    have hn := abs_le.mp h
    have hh := abs_le.mp hb
    unfold Network.score at *
    split_ifs at * <;> grind
  · simp only [rect]
    split
    · apply wl
      simp only [stageL,stageR,finishAt]
      omega
    · exact empty_miss
  · simp only [rect]
    split
    · subst i
      apply box_go.mpr
      intro e _
      have hx : |bits p key - bits z key| ≤ 1/2 := hz.1 _
      change z.2 .g = 4 at e
      change 1 < bits z key
      rcases door with h|h
      · linarith [(abs_le.mp (hz.2.2 .g)).1]
      · linarith [(abs_le.mp hx).2]
    · exact empty_miss
  all_goals simp only [rect]
  all_goals try split_ifs
  all_goals first
    | exact empty_miss
    | exact lb _ _
    | exact rb _ _
    | apply lt
    | apply rt
    | apply wl
    | apply wr
  all_goals subst_vars
  all_goals simp only [stageL,stageR,finishAt] <;> omega

#print axioms clearance
end FreeNet.Distributed
