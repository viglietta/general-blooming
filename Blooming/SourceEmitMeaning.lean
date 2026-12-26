import SourceEmit

namespace FreeNet.Source.Wire
open Complexity ConvexUnfolding Bridge
open SectionF.RegisteredListFold (encodeList encodeList_length)
open SectionE.RegisteredPairMaps

variable {n : Nat} {α : Type}

private theorem list_inj : Function.Injective encodeList := by
  intro xs
  induction xs with
  | nil =>
    intro ys eq
    have h := encodeList_length ys
    rw [←eq] at h
    exact (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)).symm
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) eq
    · have h := encodeList_length (x::xs)
      rw [eq] at h
      simp [encodeList] at h
    have a := congrArg firstWord eq
    have b := congrArg secondWord eq
    simp only [encodeList,firstWord_pair,secondWord_pair] at a b
    rw [a,ih b]

def every (w : Word) (P : Word → Prop) := ∃ xs, encodeList xs = w ∧ ∀ a ∈ xs, P a

theorem every_total (xs : List α) (h : ∀ x, x ∈ xs) (f : α → Word) (P : Word → Prop) :
    every (encodeList (xs.map f)) P ↔ ∀ x, P (f x) := by
  constructor
  · rintro ⟨ys,e,k⟩
    rw [list_inj e] at k
    exact fun x => k _ (List.mem_map.mpr ⟨x,h x,rfl⟩)
  · intro k
    refine ⟨_,rfl,?_⟩
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact k x

abbrev Assignment := Word → Bool

def follows (x : Assignment) (v : Word) := x v.tail = v.headD false

def passes (x : Assignment) : Word → Prop
  | [false,false] => True
  | false :: true :: t => follows x t
  | true :: false :: t =>
    follows x (firstWord t) ∨ (follows x (firstWord (secondWord t)) ∧
      follows x (firstWord (secondWord (secondWord t))))
  | true :: true :: t =>
    follows x (firstWord t) ∨ follows x (firstWord (secondWord t)) ∨
      follows x (firstWord (secondWord (secondWord t)))
  | _ => False

def starts (w : Word) (x : Assignment) :=
  every (firstWord w) (follows x) ∧
    every (secondWord w) (fun b => every (firstWord b) (follows x))

def legal (w : Word) (x : Assignment) :=
  every (secondWord w) (fun b => every (secondWord b) (passes x))

def tableReach (w : Word) : Prop :=
  ∃ x, starts w x ∧ Relation.ReflTransGen (Flip (legal w)) x (fun _ => true)

variable (I : SingleCut.Instance n) (x : Assignment)

def view (e : Marked.Edges I) := x (edgeKey I e)

theorem starts_spec : starts (wiring I) x ↔ view I x = Marked.start I := by
  rw [starts,wiring,firstWord_pair,secondWord_pair,
    every_total _ I.problem.cover, every_total _ List.mem_finRange]
  constructor
  · rintro ⟨a,b⟩
    funext e
    rcases e with i|⟨j,p⟩
    · exact a i
    specialize b j
    rw [blockSpec,firstWord_pair,every_total _ ports_cover] at b
    exact b p
  · intro h
    refine ⟨fun i => congrFun h (.inl i),?_⟩
    intro j
    rw [blockSpec,firstWord_pair,every_total _ ports_cover]
    exact fun p => congrFun h (pin j p)

theorem passes_spec (g : Gate α) (f : α → Word) :
    passes x (encodeGate f g) ↔ g.holds (fun i => follows x (f i)) := by
  cases g <;> simp only [encodeGate,Gate.holds,passes,encodeList,firstWord_pair,secondWord_pair]

theorem legal_spec : legal (wiring I) x ↔ (Marked.net I).legal (view I x) := by
  rw [legal,wiring,secondWord_pair,every_total _ List.mem_finRange,Network.legal,Prod.forall]
  apply forall_congr'
  intro j
  rw [blockSpec,secondWord_pair,every_total _ tests_cover]
  exact forall_congr' (fun t => passes_spec x _ _)

end FreeNet.Source.Wire
