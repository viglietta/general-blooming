import SourceSpaceVerify

namespace Bridge.SourceSpace
open Complexity SingleCut ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic

abbrev Bits (m : Nat) := {w : Word // w.length = m}
def width (w : Word) := (firstWord w).length + 1
def init (w : Word) : Bits (width w) := ⟨false :: firstWord w,rfl⟩
def goal (w : Word) : Bits (width w) := ⟨true :: firstWord w,rfl⟩
def indexBit (w x : Word) := (x.drop (marked w).length).headD false
def edge (w x y : Word) :=
  clean w && !x.headD false && check w x.tail &&
  ((y.headD false && !decide (indexBit w x.tail = indexBit w (firstWord w))) ||
    (!y.headD false && check w y.tail && changed x.tail y.tail))

theorem edge_poly {f g h : Word → Word} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime h) : PolyTime (fun w => [edge (f w) (g w) (h w)]) :=
  both (both (both (clean_poly hf) (neg (head_poly hg))) (check_poly hf (tail_poly hg)))
    (either (both (head_poly hh) (neg (headEq
      (drop_poly (tail_poly hg) (marked_poly.comp hf))
      (drop_poly (fp hf) (marked_poly.comp hf)))))
      (both (both (neg (head_poly hh)) (check_poly hf (tail_poly hh)))
        (changed_poly (tail_poly hg) (tail_poly hh))))

def decode (m i : Nat) : Bits m := ⟨Controller.field m i,Controller.length_field m i⟩

theorem covers (m : Nat) (a : Bits m) : ∃ i < 2^m, decode m i = a := by
  obtain ⟨x,rfl⟩ := a
  exact ⟨value x,value_lt_pow_length x,Subtype.ext (field_value x)⟩

variable {m n : Nat}

def adj (w : Word) (a b : Bits m) := edge w a.val b.val
def walk (w : Word) := Reach (fun a b : Bits (width w) => adj w a b = true)
def graph (w : Word) := Space.path (adj w) (decode (width w)) (width w) (init w) (goal w)

theorem graph_walk (w : Word) : graph w = true ↔ walk w (init w) (goal w) :=
  Space.path_iff _ _ _ (covers _) _ _

theorem graph_clean {w : Word} (h : graph w = true) : clean w = true := by
  have e := (graph_walk w).mp h
  suffices ∀ a b, walk w a b → a ≠ b → clean w = true from
    this _ _ e (fun he => by
      have t := congrArg Subtype.val he
      simp [init,goal] at t)
  intro a b p ne
  cases p with
  | refl => exact (ne rfl).elim
  | step e _ => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp e).1).1).1

variable (I : Instance n)

def active (x : Fin n → Bool) : Bits (width (NCLWord.encode I)) :=
  ⟨false :: List.ofFn x,by simp [width]⟩

theorem act_start : init (NCLWord.encode I) = active I I.start := by
  apply Subtype.ext
  simp [active,init]

theorem active_adj (x y : Fin n → Bool) :
    adj (NCLWord.encode I) (active I x) (active I y) = true ↔
      Flip (Marked.valid I.nodes) x y := by
  simp [adj,active,edge,clean_encode,check_encode,changed_iff,Flip]

theorem active_end (x : Fin n → Bool) (a : Bits (width (NCLWord.encode I)))
    (ha : a.val.headD false = true) :
    adj (NCLWord.encode I) (active I x) a = true ↔
      Marked.valid I.nodes x ∧ x I.marked ≠ I.start I.marked := by
  simp only [adj,edge,ha]
  simp [active,clean_encode,check_encode,indexBit,List.head?_drop]

theorem classify (b : Bits (width (NCLWord.encode I))) :
    b.val.headD false = true ∨ ∃ x, b = active I x := by
  obtain ⟨w,hw⟩ := b
  cases w with
  | nil => simp [width] at hw
  | cons h t =>
    cases h with
    | true => exact Or.inl rfl
    | false =>
      right
      have e : t.length = n := by simpa [width] using hw
      let x : Fin n → Bool := fun i => t.get ⟨i.val,by rw [e];exact i.isLt⟩
      have eq : t = List.ofFn x := by
        apply List.ext_getElem <;> simp [x,e]
      exact ⟨x,Subtype.ext (congrArg (List.cons false) eq)⟩

theorem active_path (x y : Fin n → Bool)
    (h : Reach (Flip (Marked.valid I.nodes)) x y) :
    walk (NCLWord.encode I) (active I x) (active I y) :=
  Reach.lift _ (fun e => .single ((active_adj I _ _).mpr e)) h

theorem escape {a b : Bits (width (NCLWord.encode I))} (h : walk (NCLWord.encode I) a b) :
    ∀ x, a = active I x → b.val.headD false = true →
      ∃ y, Reach (Flip (Marked.valid I.nodes)) x y ∧ y I.marked ≠ I.start I.marked := by
  induction h with
  | refl =>
    rintro x rfl e
    contradiction
  | @step a v b e _ ih =>
    rintro x rfl hb
    rcases classify I v with hv | ⟨u,rfl⟩
    · exact ⟨x,.refl _,((active_end I x v hv).mp e).2⟩
    obtain ⟨y,path,hy⟩ := ih u rfl hb
    exact ⟨y,.step ((active_adj I x u).mp e) path,hy⟩

theorem graph_encode : graph (NCLWord.encode I) = true ↔ I.canReverse := by
  rw [graph_walk,act_start]
  constructor
  · exact fun h => escape I h _ rfl rfl
  rintro ⟨y,h,diff⟩
  have valid : Marked.valid I.nodes y := by
    have keep {x z} (p : Reach (Flip (Marked.valid I.nodes)) x z) :
        Marked.valid I.nodes x → Marked.valid I.nodes z := by
      induction p with
      | refl => exact id
      | step e _ ih => exact fun _ => ih e.2.1
    exact keep h I.legal
  exact (active_path I _ _ h).trans (.single ((active_end I y _ rfl).mpr ⟨valid,diff⟩))

theorem graph_iff (w : Word) : graph w = true ↔ NCLWord.language w := by
  rw [NCLWord.exact]
  constructor
  · intro h
    obtain ⟨n,I,rfl⟩ := (clean_exact w).mp (graph_clean h)
    exact ⟨n,I,rfl,(graph_encode I).mp h⟩
  rintro ⟨n,I,rfl,h⟩
  exact (graph_encode I).mpr h

end Bridge.SourceSpace
