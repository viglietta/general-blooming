import SolverTreeJoin
import SolverTreeMount

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rim
variable {ι κ : Type}

abbrev Core (ι : Type) := (ι ⊕ Fin 2) ⊕ ι
abbrev Panel (ι κ : Type) := Core ι ⊕ (Σ _ : κ, Fin 2)

def port (x : Bool × ι) : Core ι :=
  if x.1 then .inr x.2 else .inl (.inl x.2)

def spine (F B : Rooted ι) : Rooted (Core ι) :=
  (F.join (Rooted.line 1) B.root).join B (.inr 1)

def jacket (F B : Rooted ι) (attach : κ → Bool × ι) : Rooted (Panel ι κ) :=
  (spine F B).mount (fun _ => Rooted.line 1) (fun k => port (attach k))

def top (i : ι) : Panel ι κ := .inl (.inl (.inl i))
def bottom (i : ι) : Panel ι κ := .inl (.inr i)
def link (b : Fin 2) : Panel ι κ := .inl (.inl (.inr b))
def strip (k : κ) (b : Fin 2) : Panel ι κ := .inr ⟨k,b⟩

variable (F B : Rooted ι) (a : κ → Bool × ι)

theorem top_step (i j : ι) :
    (jacket F B a).step (top i) (top j) ↔ F.step i j := by
  simp only [jacket,top,Rooted.mount_main,spine,Rooted.join_left]

theorem bottom_step (i j : ι) :
    (jacket F B a).step (bottom i) (bottom j) ↔ B.step i j := by
  simp only [jacket,bottom,Rooted.mount_main,spine,Rooted.join_right]

theorem chain :
    (jacket F B a).step (link 0) (top B.root) ∧
    (jacket F B a).step (link 1) (link 0) ∧
    (jacket F B a).step (bottom B.root) (link 1) := by
  simp only [jacket,link,top,bottom,Rooted.mount_main,spine,Rooted.join_left,
    Rooted.join_link,Rooted.join_right]
  exact ⟨⟨rfl,by trivial⟩,⟨by decide,rfl⟩,by trivial,by trivial⟩

theorem branch (k : κ) :
    (jacket F B a).step (strip k 1) (strip k 0) ∧
    (jacket F B a).step (strip k 0) (.inl (port (a k))) := by
  simp only [jacket,strip,Rooted.mount_local,Rooted.mount_link]
  exact ⟨⟨by decide,rfl⟩,rfl,by trivial⟩

theorem count [Fintype ι] [Fintype κ] :
    Fintype.card (Panel ι κ) = 2*Fintype.card ι + 2 + 2*Fintype.card κ := by
  let eq : (Σ _ : κ, Fin 2) ≃ (κ × Fin 2) :=
    ⟨fun i => (i.1,i.2),fun i => ⟨i.1,i.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp [Panel,Core,Fintype.card_congr eq]
  omega

#print axioms chain
#print axioms branch
#print axioms count
end Rim
end
end TriangleTree.Growth
