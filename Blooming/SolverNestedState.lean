import SolverNested
import SolverBandSearch

namespace Bridge.Workspace.Descent
open Complexity SingleCut SourceSpace
open scoped Classical
noncomputable section

structure Network (X : Type) where
  code : X → Word
  value : X → Bool
  rank : X → ℕ
  width : X → ℕ
  cap : X → ℕ
  src : ∀ x, Bits (width x)
  dst : ∀ x, Bits (width x)
  call : ∀ x, Bits (width x) → Bits (width x) → X
  used : ∀ x, (code x).length ≤ cap x
  size : ∀ x, width x ≤ cap x
  smaller : ∀ x i j, 0 < rank x → rank (call x i j) < rank x
  keep : ∀ x i j, 0 < rank x → cap (call x i j) ≤ cap x
  reach : ∀ x, 0 < rank x → (value x = true ↔
    Reach (fun i j => value (call x i j) = true) (src x) (dst x))

namespace Network
variable {X : Type} (G : Network X)

structure Frame where
  x : X
  a : Bits (G.width x)
  b : Bits (G.width x)
  depth : ℕ
  word : Word
  depth_le : depth ≤ G.width x
  room : word.length ≤ G.width x

def init (x : X) : G.Frame :=
  ⟨x,G.src x,G.dst x,G.width x,[],le_rfl,Nat.zero_le _⟩

def search (x : X) :=
  SingleCut.Space.search (fun i j => G.value (G.call x i j))
    (decode (G.width x)) (G.width x)

namespace Frame
variable {G} (q : G.Frame)

def width := G.width q.x
def wait := q.width - q.word.length

def fill (w : Word) : Bits q.width := Succinct.resize q.width (q.word ++ w)

def succeeds (d : ℕ) (j : Bits q.width) :=
  G.search q.x d q.a j = true ∧ G.search q.x d j q.b = true

def viable (d : ℕ) := ∃ w : Word, w.length = q.wait ∧ q.succeeds d (q.fill w)

def result :=
  if G.rank q.x = 0 then G.value q.x
  else if q.depth = 0 then G.search q.x 0 q.a q.b
  else decide (q.viable (q.depth-1))

theorem reset (empty : q.word = []) (high : 0 < G.rank q.x) :
    q.result = G.search q.x q.depth q.a q.b := by
  rw [result,ite_eq_right high.ne']
  cases h : q.depth with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,search,SingleCut.Space.search,SingleCut.Space.scan_iff]
    constructor
    · rintro ⟨w,hw,yes⟩
      have len : w.length = q.width := by simpa [wait,empty] using hw
      let u : Bits q.width := ⟨w,len⟩
      obtain ⟨i,hi,eq⟩ := covers _ u
      refine ⟨i,hi,?_⟩
      change decode (G.width q.x) i = u at eq
      rw [eq,Bool.and_eq_true_iff]
      have e : q.fill w = u := by
        rw [fill,empty,List.nil_append]
        exact Succinct.resize_ok u
      rw [e] at yes
      exact yes
    · rintro ⟨i,_,h⟩
      let u := decode q.width i
      refine ⟨u.val,by simpa [wait,empty] using u.property,?_⟩
      have e : q.fill u.val = u := by
        rw [fill,empty,List.nil_append]
        exact Succinct.resize_ok u
      rw [e]
      exact Bool.and_eq_true_iff.mp h

end Frame

theorem init_result (x : X) : (G.init x).result = G.value x := by
  by_cases h : G.rank x = 0
  · exact ite_eq_left h
  have pos := Nat.pos_of_ne_zero h
  rw [Frame.reset _ rfl pos,Bool.eq_iff_iff,G.reach x pos]
  exact SingleCut.Space.path_iff _ _ _ (covers _) _ _

#print axioms init_result
end Network
end
end Bridge.Workspace.Descent
