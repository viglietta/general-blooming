import CompileNodes

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones concat concat_spec concat_poly range_spec)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime)
open Sweep

def Computes {X : Type} (s f : X → Word) : Prop :=
  ∃ u : Word → Word, PolyTime u ∧ ∀ x, u (s x) = f x

namespace Computes
variable {X Y : Type} {s f g h : X → Word}
theorem source (s : X → Word) : Computes s s := ⟨id,polyTime_id,fun _ => rfl⟩
theorem const (s : X → Word) (b : Word) : Computes s (fun _ => b) :=
  ⟨_,const_poly b,fun _ => rfl⟩
theorem change (a : Computes s f) (e : ∀ x, f x = g x) : Computes s g := (funext e) ▸ a
theorem lift {t : Y → Word} (a : Computes s f) (v : Y → X) (b : Computes t (fun y => s (v y))) :
    Computes t (fun y => f (v y)) := by
  obtain ⟨u,p,e⟩ := a
  obtain ⟨z,r,d⟩ := b
  exact ⟨_,p.comp r,fun y => by simp only [Function.comp_apply,d,e]⟩
theorem map (a : Computes s f) {u : Word → Word} (p : PolyTime u) :
    Computes s (fun x => u (f x)) := by
  obtain ⟨v,r,e⟩ := a
  exact ⟨_,p.comp r,fun x => by simp only [Function.comp_apply,e]⟩
theorem pair (a : Computes s f) (b : Computes s g) :
    Computes s (fun x => pairWords (f x) (g x)) := by
  obtain ⟨u,p,e⟩ := a
  obtain ⟨v,r,d⟩ := b
  exact ⟨_,pair_poly p r,fun x => by rw [e,d]⟩
theorem combine (a : Computes s f) (b : Computes s g) (u : Word → Word → Word)
    (p : ∀ {i j : Word → Word}, PolyTime i → PolyTime j → PolyTime (fun w => u (i w) (j w))) :
    Computes s (fun x => u (f x) (g x)) := by
  obtain ⟨v,r,d⟩ := a
  obtain ⟨z,q,e⟩ := b
  exact ⟨_,p r q,fun x => by rw [d,e]⟩
theorem cat (a : Computes s f) (b : Computes s g) :
    Computes s (fun x => f x ++ g x) := a.combine b (· ++ ·) cat_poly
theorem fst (a : Computes s (fun x => pairWords (f x) (g x))) :
    Computes s f := (a.map firstWord_polyTime).change fun _ => firstWord_pair _ _
theorem snd (a : Computes s (fun x => pairWords (f x) (g x))) :
    Computes s g := (a.map secondWord_polyTime).change fun _ => secondWord_pair _ _
theorem choose (a : Computes s f) (b : Computes s g) (c : Computes s h) :
    Computes s (fun x => if (f x).headD false then g x else h x) := by
  obtain ⟨v,r,d⟩ := a
  obtain ⟨z,q,e⟩ := b
  obtain ⟨u,p,i⟩ := c
  exact ⟨_,cond_poly r q p,fun x => by rw [d,e,i]⟩

variable {A : X → Type} {c : ∀ x, A x → Word}
def extend (s : X → Word) (c : ∀ x, A x → Word) (y : Sigma A) := pairWords (s y.1) (c y.1 y.2)
theorem outer (s : X → Word) (c : ∀ x, A x → Word) :
    Computes (extend s c) (fun y => s y.1) :=
  ⟨firstWord,firstWord_polyTime,fun _ => firstWord_pair _ _⟩
theorem inner (s : X → Word) (c : ∀ x, A x → Word) :
    Computes (extend s c) (fun y => c y.1 y.2) :=
  ⟨secondWord,secondWord_polyTime,fun _ => secondWord_pair _ _⟩
theorem weaken (a : Computes s f) (c : ∀ x, A x → Word) :
    Computes (extend s c) (fun y => f y.1) := a.lift Sigma.fst (outer s c)

theorem many {l : ∀ x, List (A x)} (u : ∀ x, A x → Word)
    (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Computes (extend s c) (fun y => u y.1 y.2)) :
    Computes s (fun x => (l x).flatMap (u x)) := by
  obtain ⟨v,r,d⟩ := a
  obtain ⟨z,q,e⟩ := b
  refine ⟨_,concat_poly q polyTime_id r,fun x => ?_⟩
  rw [concat_spec _ _ _ _ _ (d x),List.flatMap_map]
  congr 1
  exact funext fun j => e ⟨x,j⟩

def num {n : X → ℕ} (x : X) (i : Fin (n x)) := ones i.val
theorem range {n : X → ℕ} (a : Computes s (fun x => ones (n x))) :
    Computes s (fun x => encodeList ((List.finRange (n x)).map (num (n:=n) x))) := by
  apply (a.map rangeW_polyTime).change
  intro x
  rw [range_spec,← Bridge.Emit.range_fin,List.map_map]
  rfl
end Computes
#print axioms Computes.many
end FiniteDrawing.Compile.Serial
