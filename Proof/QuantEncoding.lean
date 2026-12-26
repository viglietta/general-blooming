import QuantShellTime

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Quant
open TriangleTree.Deform
open FiniteDrawing.Binary (pack)
open SectionF.RegisteredListFold (encodeList)
open Bridge.Emit (ones_length)

variable {m H N : ℕ}

theorem pack_cost {A : Type} {c : A → Word} (l : List A) (h : ∀ i ∈ l, (c i).length ≤ N) :
    (pack c l).length ≤ l.length*(2*N+1) := by
  induction l with
  | nil => simp [pack,encodeList]
  | cons i t ih =>
    have u := ih (fun j e => h j (List.mem_cons_of_mem _ e))
    have v := h i (List.mem_cons_self ..)
    change (pairWords (c i) (pack c t)).length ≤ _
    rw [pairWords_length,List.length_cons,Nat.succ_mul t.length]
    omega

theorem tag_cost (i : Fin m) : (tag i).length ≤ m := by
  rw [tag,ones_length]
  exact i.isLt.le

theorem site_cost (u : Site (Fin m)) : (siteCode u).length ≤ 15*m+7 := by
  simp only [siteCode,pairWords_length]
  have := tag_cost u.a
  have := tag_cost u.b
  have := tag_cost u.c
  have := tag_cost u.d
  have := tag_cost u.x
  have := tag_cost u.y
  omega

theorem step_cost (v : Site (Fin m) × Bool) : (stepCode v).length ≤ 30*m+16 := by
  simp only [stepCode,pairWords_length,List.length_cons,List.length_nil]
  have := site_cost v.1
  omega

theorem location_cost (v : Address (Fin m)) (h : v.path.length ≤ H) :
    (addressCode v).length ≤ 2*(H*(60*m+33))+30*m+20 := by
  have c := pack_cost (c:=stepCode) v.path (fun i _ => step_cost i)
  rw [show 2*(30*m+16)+1 = 60*m+33 by omega] at c
  have u := c.trans (Nat.mul_le_mul_right _ h)
  have t := site_cost v.site
  simp only [addressCode,pairWords_length,List.length_cons,List.length_nil]
  omega

theorem record_count {α : Type} (t : Tagged α) (a b c d : α) :
    2*(routes t a b c d).length = t.keys.length := by
  induction t generalizing a b c d with
  | tip => rfl
  | fork x y l r L R =>
    simp only [routes,Tagged.keys,List.length_cons,List.length_append,List.length_map]
    have := L a x c y
    have := R b x d y
    omega

theorem path_count (w : Plan m)
    (h : ([w.a,w.b,w.c,w.d] ++ w.t.keys ++ w.u.keys).Nodup) :
    4+2*w.paths.length ≤ m := by
  let xs := [w.a,w.b,w.c,w.d] ++ w.t.keys ++ w.u.keys
  have e : xs.length ≤ m := by
    rw [← List.toFinset_card_of_nodup h]
    simpa only [Fintype.card_fin] using Finset.card_le_univ xs.toFinset
  simp only [xs,List.length_append,List.length_cons,List.length_nil] at e
  rw [Plan.paths,List.length_append]
  have := record_count w.t w.a w.b w.c w.d
  have := record_count w.u w.a w.b w.c w.d
  omega

def overhead (m H : ℕ) := 18*m+9 + m*(2*(2*(H*(60*m+33))+30*m+20)+1)

theorem plan_cost (w : Plan m) (f : Fin m → R) (h : w.Well f H) :
    w.code.length ≤ overhead m H := by
  obtain ⟨_,l,r,nd⟩ := h
  have n : w.paths.length ≤ m := by have := path_count w nd; omega
  have bound : ∀ z ∈ w.paths, z.path.length ≤ H := by
    intro z hz
    rcases List.mem_append.mp hz with e|e
    · exact (Nat.le_succ _).trans ((route_short f _ _ _ _ _ _ e).trans l.2.2.2.2.2)
    · exact (Nat.le_succ _).trans ((route_short f _ _ _ _ _ _ e).trans r.2.2.2.2.2)
  have u := (pack_cost (c:=addressCode) w.paths (fun z hz => location_cost z (bound z hz))).trans
    (Nat.mul_le_mul_right _ n)
  have := tag_cost w.a
  have := tag_cost w.b
  have := tag_cost w.c
  have := tag_cost w.d
  simp only [Plan.code,pairWords_length,overhead]
  omega

theorem input_cost (vs : List V) (k H : ℕ) (w : Plan vs.length)
    (spec : w.Well (lift ∘ vs.get) H) :
    (rationalInput vs k H w).length ≤
      2*((pack vcode vs).length+k+H)+3+overhead vs.length H := by
  have := plan_cost w _ spec
  simp only [rationalInput,pairWords_length,ones_length]
  omega

theorem rational_solid (d : ℕ) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (vs : List V) (k H : ℕ) (w : Plan vs.length),
      w.Well (lift ∘ vs.get) H → 2^H ≤ ((rationalInput vs k H w).length+2)^d →
      ∃ (q : Fin vs.length → V) (ts : List (Triangle (Fin vs.length))),
        u (rationalInput vs k H w) =
          pairWords (pack vcode (List.ofFn q)) (pack triangleCode ts) ∧
        (∀ j ∈ ts, j.Valid q) ∧ (∀ i, dist (lift (q i)) (lift (vs.get i)) < EffectivePlane.step k) ∧
        (∀ z : ℝ, 0 < z → General (fun i => z • lift (q i))) ∧ FileFor ts q ∧
        ∀ (K : Set (Set (Fin vs.length))) (δ : ℝ), EffectivePlane.step k ≤ δ/4 →
          Gap K (lift ∘ vs.get) δ → BoundsBall (TriangleTree.Deform.mesh K (lift ∘ vs.get)) →
          BoundsBall (TriangleTree.Deform.mesh K (lift ∘ q)) ∧ Gap K (lift ∘ q) (δ/2) ∧
          ∃ U, Moves K (lift ∘ vs.get) (lift ∘ q) U := by
  obtain ⟨u,h,p⟩ := rational_shell d
  refine ⟨u,h,?_⟩
  intro vs k H w spec len
  obtain ⟨q,ts,t,v,close,g,file⟩ := p vs k H w spec len
  refine ⟨q,ts,t,v,close,g,file,?_⟩
  intro K δ small gap ball
  have near (i) : dist ((lift ∘ q) i) ((lift ∘ vs.get) i) ≤ δ/4 := (close i).le.trans small
  exact ⟨gap.ball near ball,gap.survives near,gap.realize near⟩

#print axioms input_cost
#print axioms rational_solid
end PairedInteger.PathList
end
