import SourceSpaceRead

namespace Bridge.SourceSpace
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration

def check (w x : Word) :=
  decide (iter advance (count w).length (pairWords x (body w)) = pairWords x [])

def clean (w : Word) :=
  decide (w = pairWords (firstWord w) (marked w ++ false :: (count w ++ false :: body w))) &&
    !decide ((firstWord w).drop (marked w).length = []) && check w (firstWord w)

variable {f g : Word → Word}

theorem check_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [check (f w) (g w)]) :=
  eq_poly (iterateWith_polyTime _ _ _
    (iterateWord_polyTime_of_nonexpanding _ advance_poly advance_bound)
    (pair_poly hg (body_poly.comp hf)) (count_poly.comp hf))
    (pair_poly hg (const_poly []))

theorem clean_poly (hf : PolyTime f) : PolyTime (fun w => [clean (f w)]) :=
  both (both (eq_poly hf (pair_poly (fp hf) (cat_poly (marked_poly.comp hf)
    (prepend (const_poly [false]) (cat_poly (count_poly.comp hf)
      (prepend (const_poly [false]) (body_poly.comp hf)))))))
    (neg (eq_poly (drop_poly (fp hf) (marked_poly.comp hf)) (const_poly []))))
    (check_poly hf (fp hf))

variable {n : Nat}

theorem check_encode (I : Instance n) (x : Fin n → Bool) :
    check (NCLWord.encode I) (List.ofFn x) = true ↔ SingleCut.Marked.valid I.nodes x := by
  rw [check,decide_eq_true_eq,count_spec,body_spec,ones_length,run_nodes]
  constructor
  · rintro ⟨vs,h,e,hv⟩
    have a := NCLWord.nodes_roundtrip I.nodes
    rw [e,← h,NCLWord.nodes_roundtrip] at a
    have he := (Prod.mk.inj (Option.some.inj a)).1
    exact he ▸ hv
  exact fun h => ⟨_,rfl,rfl,h⟩

theorem clean_encode (I : Instance n) : clean (NCLWord.encode I) = true := by
  simp only [clean,Bool.and_eq_true,first_spec,marked_spec,count_spec,body_spec,
    ones_length,check_encode,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    List.drop_eq_nil_iff,List.length_ofFn]
  exact ⟨⟨by simp [NCLWord.encode,NCLWord.unary,ones],Nat.not_le.mpr I.marked.isLt⟩, I.legal⟩

theorem ones_marked (w : Word) : marked w = ones (marked w).length := by
  simp [marked,amount]

theorem ones_count (w : Word) : count w = ones (count w).length := by
  simp [count,amount]

theorem clean_exact (w : Word) : clean w = true ↔ ∃ n, ∃ I : Instance n, w = NCLWord.encode I := by
  constructor
  · simp only [clean,Bool.and_eq_true,check,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not,List.drop_eq_nil_iff,Nat.not_le]
    rintro ⟨⟨e,h⟩,ok⟩
    let n := (firstWord w).length
    let x : Fin n → Bool := fun i => (firstWord w).get i
    have hx : List.ofFn x = firstWord w := by apply List.ext_getElem <;> simp [x,n]
    rw [← hx] at ok
    obtain ⟨vs,hv,hb,legal⟩ := (run_nodes _ _ _).mp ok
    refine ⟨n,⟨vs,x,⟨_,h⟩,legal⟩,?_⟩
    rw [NCLWord.encode]
    dsimp only
    rw [hx,hv,← hb]
    refine e.trans ?_
    unfold NCLWord.unary
    rw [show List.replicate (marked w).length true = marked w from (ones_marked w).symm,
      show List.replicate (count w).length true = count w from (ones_count w).symm]
    simp [List.append_assoc]
  · rintro ⟨n,I,rfl⟩
    exact clean_encode I

def changed (u v : Word) :=
  ExchangeScan.scan (true::u) (false::v) || ExchangeScan.scan (false::u) (true::v)

theorem scan_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [ExchangeScan.scan (f w) (g w)]) :=
  polyTime_congr (fun _ => GateBit.Scan.spec _ _) (GateBit.Scan.poly.comp (pair_poly hf hg))

theorem changed_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [changed (f w) (g w)]) :=
  either (scan_poly (prepend (const_poly [true]) hf) (prepend (const_poly [false]) hg))
    (scan_poly (prepend (const_poly [false]) hf) (prepend (const_poly [true]) hg))

def extend (b : Bool) (x : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases b x

theorem exchange_true (x y : Fin n → Bool) (a : Bool) :
    ExchangeScan.Exchange (extend a x) (extend (!a) y) ↔
      ∃ i, x i = !a ∧ y i = a ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro ⟨i,j,hi,hi',hj,hj',eq⟩
    have h : (0 : Fin (n+1)) = i ∨ (0 : Fin (n+1)) = j := by
      by_cases u : (0 : Fin (n+1)) = i
      · exact Or.inl u
      by_cases v : (0 : Fin (n+1)) = j
      · exact Or.inr v
      have e := eq 0 u v
      cases a <;> simp [extend] at e
    rcases h with h|h
    · subst i
      cases j using Fin.cases with
      | zero => simp [hi] at hj
      | succ j =>
        have h : a = true := hi
        exact ⟨j,by simpa [extend,h] using hj,by simpa [extend,h] using hj',
          fun k ne => by simpa [extend] using eq k.succ k.succ_ne_zero (by simpa)⟩
    · subst j
      cases i using Fin.cases with
      | zero => simp [hi] at hj
      | succ i =>
        have h : a = false := hj
        exact ⟨i,by simpa [extend,h] using hi,by simpa [extend,h] using hi',
          fun k ne => by simpa [extend] using eq k.succ (by simpa) k.succ_ne_zero⟩
  · rintro ⟨i,hx,hy,eq⟩
    cases a
    · refine ⟨i.succ,0,by simpa [extend] using hx,by simpa [extend] using hy,rfl,rfl,?_⟩
      intro j
      cases j using Fin.cases
      · simp
      · simp [extend]; grind
    · refine ⟨0,i.succ,rfl,rfl,by simpa [extend] using hx,by simpa [extend] using hy,?_⟩
      intro j
      cases j using Fin.cases
      · simp
      · simp [extend]; grind

theorem changed_iff (x y : Fin n → Bool) :
    changed (List.ofFn x) (List.ofFn y) = true ↔
      ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  have e (a : Bool) (x : Fin n → Bool) : List.ofFn (extend a x) = a :: List.ofFn x := by
    simp [extend,List.ofFn_succ]
  have g (a : Bool) : ExchangeScan.scan (a :: List.ofFn x) ((!a) :: List.ofFn y) = true ↔
      ∃ i, x i = !a ∧ y i = a ∧ ∀ j, j ≠ i → x j = y j := by
    rw [← e,← e,ExchangeScan.cuts,exchange_true]
  unfold changed
  rw [Bool.or_eq_true]
  refine (or_congr (g true) (g false)).trans ?_
  constructor
  · rintro (⟨i,hx,hy,eq⟩|⟨i,hx,hy,eq⟩) <;> exact ⟨i,by simp [hx,hy],eq⟩
  · rintro ⟨i,h,eq⟩
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at h
    · exact Or.inl ⟨i,hx,hy,eq⟩
    · exact Or.inr ⟨i,hx,hy,eq⟩

end Bridge.SourceSpace
