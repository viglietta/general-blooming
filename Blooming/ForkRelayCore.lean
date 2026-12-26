import SolverShellShiftTags
import CompactRelayCore

noncomputable section
namespace FreeNet.ForkRelay
open scoped Classical

variable {E V : Type} [Fintype V] (G : Network E V)

abbrev Uses (i : E) := CompactRelay.Uses G i
abbrev Slot (i : E) := CompactRelay.Slot G i
abbrev Link := CompactRelay.Link G
abbrev Edge := CompactRelay.Edge G
abbrev Row := V ⊕ Link G
abbrev middle := CompactRelay.middle G
abbrev prev := CompactRelay.prev G
abbrev next := CompactRelay.next G
abbrev project := CompactRelay.project G

def owner : Edge G → E
  | .inl p => p.1
  | .inr p => p.1

def copy (a : E → Bool) (e : Edge G) := a (owner G e)

@[simp] theorem project_copy (a : E → Bool) : project G (copy G a) = a := rfl

theorem finish : copy G (fun _ : E => true) = fun _ => true := rfl

variable [FreeNet.SerialTag V]

def slot (j : V) (i : E) (h : ((G.gate j).band i).isSome) :
    Fin (2 * Fintype.card (Uses G i)) :=
  let n := Fintype.card (Uses G i)
  let k := SerialTag.rank (A:=Uses G i) ⟨j,h⟩
  if G.pos j i then ⟨k.val, by omega⟩ else ⟨n+k.val, by dsimp [n]; omega⟩

def read (j : V) (i : E) : Edge G :=
  if h : ((G.gate j).band i).isSome then .inr ⟨i,slot G j i h⟩ else .inl ⟨i,middle G i⟩

@[simp] theorem owner_read (j : V) (i : E) : owner G (read G j i) = i := by
  unfold read
  split <;> rfl

theorem read_inj (j : V) : Function.Injective (read G j) := by
  intro i k eq
  simpa using congrArg (owner G) eq

theorem row_inj (i : E) {j k : V} (hj : ((G.gate j).band i).isSome)
    (hk : ((G.gate k).band i).isSome) (eq : slot G j i hj = slot G k i hk) : j = k := by
  have e : (⟨j,hj⟩ : Uses G i) = ⟨k,hk⟩ := by
    apply SerialTag.rank_inj (A:=Uses G i)
    apply Fin.ext
    simp only [slot,Fin.ext_iff] at eq
    split_ifs at eq <;> simp only at eq <;> omega
  exact congrArg Subtype.val e

def early (l : Link G) := l.2.val < Fintype.card (Uses G l.1)

theorem early_slot (j : V) (i : E) (h : ((G.gate j).band i).isSome) :
    early G ⟨i,slot G j i h⟩ ↔ G.pos j i = true := by
  cases e : G.pos j i <;> simp [early,slot,e]

def net : Network (Edge G) (Row G) where
  gate
    | .inl j => CompactRelay.rename (read G j) (G.gate j)
    | .inr l => if early G l then .both (next G l) (prev G l) (.inr l)
                  else .both (prev G l) (next G l) (.inr l)
  pos
    | .inl j,q => G.pos j (owner G q)
    | .inr l,q => if early G l then decide (q = next G l) else decide (q ≠ prev G l)

theorem simple (hs : ∀ j, (G.gate j).simple) (j : Row G) : ((net G).gate j).simple := by
  rcases j with j|l
  · have h := hs j
    change (CompactRelay.rename (read G j) (G.gate j)).simple
    cases e : G.gate j <;> rw [e] at h <;>
      simp only [CompactRelay.rename,Gate.simple,ne_eq,(read_inj G j).eq_iff] <;> exact h
  · unfold net
    simp only
    split
    · exact ⟨(CompactRelay.diff G l).symm,by simp [next,CompactRelay.next],by simp [prev,CompactRelay.prev]⟩
    · exact ⟨CompactRelay.diff G l,by simp [prev,CompactRelay.prev],by simp [next,CompactRelay.next]⟩

def Branch (x : Edge G → Bool) := ∀ l : Link G,
    (early G l → x (.inr l) = true → x (next G l) = true) ∧
    (¬ early G l → x (prev G l) = true → x (.inr l) = true)

theorem legal_iff (x : Edge G → Bool) : (net G).legal x ↔
    (∀ j, (G.gate j).holds (fun i => x (read G j i) = G.pos j i)) ∧
    CompactRelay.Chain G x ∧ Branch G x := by
  have orig (j : V) : ((net G).gate (.inl j)).holds ((net G).inward x (.inl j)) ↔
      (G.gate j).holds (fun i => x (read G j i) = G.pos j i) := by
    change (CompactRelay.rename (read G j) (G.gate j)).holds _ ↔ _
    rw [CompactRelay.holds]
    simp [Network.inward,net]
  have step (l : Link G) :
      ((net G).gate (.inr l)).holds ((net G).inward x (.inr l)) ↔
      (x (prev G l) = true → x (next G l) = true) ∧
      (early G l → x (.inr l) = true → x (next G l) = true) ∧
      (¬ early G l → x (prev G l) = true → x (.inr l) = true) := by
    have hn : Sum.inr l ≠ next G l := by simp [next,CompactRelay.next]
    have hp : Sum.inr l ≠ prev G l := by simp [prev,CompactRelay.prev]
    have hd : prev G l ≠ next G l := CompactRelay.diff G l
    by_cases e : early G l <;>
      simp [net,Network.inward,Gate.holds,e,hd,hd.symm,hn,hp] <;> grind
  constructor
  · intro h
    exact ⟨fun j => (orig j).mp (h _),fun l => ((step l).mp (h _)).1,
      fun l => ((step l).mp (h _)).2⟩
  · rintro ⟨ho,hc,hp⟩ (j|l)
    · exact (orig j).mpr (ho j)
    · exact (step l).mpr ⟨hc l,hp l⟩

theorem legal {a : E → Bool} (ha : G.legal a) : (net G).legal (copy G a) := by
  apply (legal_iff G _).mpr
  refine ⟨?_, fun _ h => h, fun _ => ⟨fun _ h => h,fun _ h => h⟩⟩
  intro j
  simpa only [copy,owner_read] using (show (G.gate j).holds (fun i => a i = G.pos j i) from ha j)

theorem project_inward {x : Edge G → Bool} (h : CompactRelay.Chain G x) (b : Branch G x)
    (j : V) (i : E) (hi : x (read G j i) = G.pos j i) : G.inward (project G x) j i := by
  unfold Network.inward
  by_cases u : ((G.gate j).band i).isSome
  · let l : Link G := ⟨i,slot G j i u⟩
    have he : early G l ↔ G.pos j i = true := early_slot G j i u
    rw [read,dite_eq_left u] at hi
    cases hs : G.pos j i
    · rw [hs] at hi
      by_contra hn
      have hm : project G x i = true := by simpa using hn
      have hn' : ¬early G l := by simp [he,hs]
      have ge : (middle G i).val ≤ l.2.castSucc.val := le_of_not_gt hn'
      have eq := (b l).2 hn' (h.mono G i (k:=middle G i) (m:=l.2.castSucc) ge hm)
      exact Bool.false_ne_true (hi.symm.trans eq)
    · rw [hs] at hi
      have e := he.mpr hs
      have le : l.2.succ.val ≤ (middle G i).val := e
      exact h.mono G i (k:=l.2.succ) (m:=middle G i) le ((b l).1 e hi)
  · rw [read,dite_eq_right u] at hi
    exact hi

theorem project_legal {x : Edge G → Bool} (h : (net G).legal x) : G.legal (project G x) := by
  obtain ⟨ho,hc,hb⟩ := (legal_iff G x).mp h
  exact fun j => CompactRelay.holds_mono _ (ho j) (project_inward G hc hb j)

theorem protectedOR (hp : G.protectedOR) : (net G).protectedOR := by
  rintro x hx (j|l)
  · obtain ⟨_,hc,hb⟩ := (legal_iff G x).mp hx
    refine CompactRelay.protected_mono (read G j) (G.gate j) (p:=(net G).inward x (.inl j))
      (hp _ (project_legal G hx) j) ?_
    intro i hi
    exact project_inward G hc hb j i (by simpa [Network.inward,net] using hi)
  · by_cases e : early G l <;> simp [net,e,Gate.protectedPair]

#print axioms protectedOR
end FreeNet.ForkRelay
