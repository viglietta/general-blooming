import GateBag
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

variable {α : Type} [DecidableEq α] {R : ∀ {Y : Type}, (Y → Word) → (Y → α) → Prop} {F : X → Finset α}

def initial {n : ℕ} (a : Fin n → α) (i : Fin n) := ∀ j, a j = a i → ¬j.val < i.val

theorem representatives {n : ℕ} (a : Fin n → α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => initial a i ∧ p (a i))).card =
    ((Finset.univ.image a).filter p).card := by
  let f := Finset.univ.filter (fun i => initial a i ∧ p (a i))
  have z : Set.InjOn a ↑f := by
    intro i hi j hj e
    have h := (Finset.mem_filter.mp hi).2.1 j e.symm
    have g := (Finset.mem_filter.mp hj).2.1 i e
    omega
  have h : f.image a = (Finset.univ.image a).filter p := by
    ext r
    simp only [f,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,⟨_,g⟩,rfl⟩
      exact ⟨⟨i,rfl⟩,g⟩
    rintro ⟨⟨i,rfl⟩,g⟩
    let t := Finset.univ.filter (fun j => a j = a i)
    have d : t.Nonempty := ⟨i,by simp [t]⟩
    have e := (Finset.mem_filter.mp (t.min'_mem d)).2
    refine ⟨t.min' d,⟨?_,e.symm ▸ g⟩,e⟩
    intro j b
    have q := t.min'_le j (by simp [t,b,e])
    exact Nat.not_lt.mpr q
  exact (Finset.card_image_iff.mpr z).symm.trans (congrArg Finset.card h)

def Compare (R : ∀ {Y : Type}, (Y → Word) → (Y → α) → Prop) :=
  ∀ {Y : Type} {t : Y → Word} {a b : Y → α}, R t a → R t b → Flag t (fun y => a y = b y)

theorem Bag.count (h : Bag s R F) (eq : Compare R) (p : X → α → Prop) [∀ x, DecidablePred (p x)]
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : Y → α),
      Computes t (fun y => s (v y)) → R t i → Flag t (fun y => p (v y) (i y))) :
    Count s (fun x => ((F x).filter (p x)).card) := by
  obtain ⟨n,u,a,e,r⟩ := h
  have z : ∀ x, ((F x).filter (p x)).card =
      (Finset.univ.filter (fun i => initial (a x) i ∧ p x (a x i))).card := by
    intro x
    rw [←e,representatives]
  simp_rw [z]
  apply amount u
  intro Y t v i c w
  refine Flag.both ?_ (k v _ c (r v i c w))
  apply every (u.lift v c) (fun y j => a (v y) j = a (v y) (i y) → ¬j.val < (i y).val)
  intro Z o b j l d
  exact implies (eq (r (fun z => v (b z)) j (c.lift b l) d)
    (r (fun z => v (b z)) (fun z => i (b z)) (c.lift b l) (w.lift b l)))
    (Flag.lt d (w.lift b l)).neg

theorem Bag.card (h : Bag s R F) (eq : Compare R) : Count s (fun x => (F x).card) :=
  (h.count eq (fun _ _ => True) (fun _ _ _ _ => Flag.yes _)).change (fun x => by simp)

end ContinuousBlooming.Drawings.Integer.Gate
end
