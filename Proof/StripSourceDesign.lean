import StripSourceFold

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed FreeNet.Distributed.DividerSpine FreeNet.Distributed.Twelve
open EffectivePlane ExplicitNormal
open EffectivePlane (residual)

variable {C : Chain} {s : ℝ} {k B m : ℕ} {a n : Plane} {right : Bool} {A : Cuts C m}
  {x y : R}

def supports (a : Plane) (p : Fin m → Plane) (r : Fin m → ℚ) : ℕ → List Plane
  | 0 => []
  | i+1 => let l := supports a p r i
           if h : i < m then l ++ [next l a (p ⟨i,h⟩) (r ⟨i,h⟩)] else l

theorem supports_spec {p : Fin m → Plane} {r : Fin m → ℚ} (ha : dot a.1 a.1 = 1)
    (unit : ∀ j, dot (p j).1 (p j).1 = 1) (perp : ∀ j, dot (p j).1 a.1 = 0)
    (hr : ∀ j, 1 ≤ (r j)^2) {i : ℕ} (hi : i ≤ m) :
    let bs := supports a p r i
    bs.length = i ∧ bends 4 bs a ∧
    ∀ ps b qs, bs = ps ++ b::qs →
      ∃ j : Fin m, ps.length = j.val ∧ b = next ps a (p j) (r j) := by
  induction i with
  | zero =>
    refine ⟨rfl,trivial,fun ps b qs e => ?_⟩
    simp [supports] at e
  | succ i ih =>
    obtain ⟨len,h,v⟩ := ih (by omega)
    let j : Fin m := ⟨i,hi⟩
    rw [supports]
    simp only [dite_eq_left (show i < m from hi)]
    refine ⟨by rw [List.length_append,len]; rfl,bends_one _ ha h (unit j) (perp j) (hr j),?_⟩
    intro ps b qs e
    rcases split_snoc e with ⟨eq,eq'⟩|⟨l,hl⟩
    · exact ⟨j,eq ▸ len,by rw [eq,eq']⟩
    · exact v ps b l hl

theorem witness (g : Ready s right A k) (root : ApproxRoot s k B a)
    {j : Fin m} (pin : Pin s right A j k B a n) (ps : List Plane) (h : bends 4 ps a)
    (r : ℚ) {d : ℝ} (hd : |d| = tolerance k) :
    ∃ y : R, residual (last ps a) y = 0 ∧ residual (next ps a n r) y = 0 ∧
      close (tolerance k/16) (unfoldPoint ps a y) (atOffset s right A j d) := by
  have size := offset_box g.2.1 g.1 right A j (hd.trans_le (tol_small g.2.2.1))
  obtain ⟨x,hx,xn,near⟩ := project_pair root.1 pin.1 pin.2.1 (root.test g j size)
    (pin.2.2.2.2 _ size)
  obtain ⟨y,hy,yn,e⟩ := next_incidence ps root.1 h hx xn r
  exact ⟨y,hy,yn,e.symm ▸ near⟩

theorem divider_traces (g : Ready s right A k) (root : ApproxRoot s k B a)
    {p : Fin m → Plane} (pins : ∀ j, Pin s right A j k B a (p j))
    {r : Fin m → ℚ} (hr : ∀ j, 1 ≤ (r j)^2) :
    let bs := supports a p r m
    bs.length = m ∧ bends 4 bs a ∧ Traces s right A k bs a id ∧
    ∀ ps b qs, bs = ps ++ b::qs →
      ∃ j : Fin m, ps.length = j.val ∧ b = next ps a (p j) (r j) ∧
        dot b.1 (last ps a).1 = ((r j)^2-1)/((r j)^2+1) ∧
        dot b.1 (push ps a (p j)).1 = 2*r j/((r j)^2+1) := by
  intro bs
  obtain ⟨len,h,v⟩ := supports_spec root.1 (fun j => (pins j).1)
    (fun j => (pins j).2.1) hr (le_refl m)
  refine ⟨len,h,?_,?_⟩
  · intro ps b qs eq
    obtain ⟨j,l,e⟩ := v ps b qs eq
    have cut := bends_prefix ps (b::qs) (eq ▸ h : bends 4 (ps++b::qs) a)
    have pin := pins j
    obtain ⟨hu,hw,hp⟩ := push_props ps root.1 cut pin.1 pin.2.1
    obtain ⟨hb,ne,nf,_⟩ := turn hu hw hp (hr j)
    obtain ⟨x,hx,xn,zx⟩ := witness g root pin ps cut (r j)
      (by rw [abs_neg,abs_of_pos (tol_positive k)] : |-tolerance k| = _)
    obtain ⟨y,hy,yn,zy⟩ := witness g root pin ps cut (r j) (abs_of_pos (tol_positive k))
    rw [e]
    exact ⟨j,x,y,by rw [zero_add,l],hb,ne,nf,hx,hy,xn,yn,zx,zy⟩
  · intro ps b qs eq
    obtain ⟨j,l,e⟩ := v ps b qs eq
    have cut := bends_prefix ps (b::qs) (eq ▸ h : bends 4 (ps++b::qs) a)
    obtain ⟨hu,hw,hp⟩ := push_props ps root.1 cut (pins j).1 (pins j).2.1
    exact ⟨j,l,e,by rw [e]; exact (turn hu hw hp (hr j)).2.2.2.2⟩

def Design (s : ℝ) (right : Bool) (A : Cuts C m) (k B : ℕ) (a n : Plane)
    (p : Fin m → Plane) : Prop :=
  Starts s right A k B a n ∧ (∀ j, Pin s right A j k B a (p j)) ∧
  ∀ r : Fin m → ℚ, (∀ j, 1 ≤ (r j)^2) →
    let bs := supports a p r m
    bs.length = m ∧ bends 4 bs a ∧ Traces s right A k bs a id ∧ Seams s right A k bs a n

theorem Ready.design (g : Ready s right A k) (root : ApproxRoot s k B a) :
    ∃ n p, Design s right A k B a n p := by
  obtain ⟨n,h⟩ := g.starts root
  choose p hp using g.pin root
  refine ⟨n,p,h,hp,fun r hr => ?_⟩
  obtain ⟨l,m,t,_⟩ := divider_traces g root hp hr
  exact ⟨l,m,t,h.2.2.2.2 _ m t⟩

theorem actual_design {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I) (extra : ℕ) :
    let S := explicit_scale I
    let k := shellBits (wire I) extra
    let s := sourceRadius (wire I)
    ∃ a l r p q, ApproxRoot s k (rootBits k) a ∧
      Design s false (Z.rowCuts S) k (rootBits k) a l p ∧
      Design s true (Z.colCuts S) k (rootBits k) a r q := by
  obtain ⟨u,v⟩ := both_rims Z extra
  obtain ⟨a,ha⟩ := u.root
  obtain ⟨l,p,hl⟩ := u.design ha
  obtain ⟨r,q,hr⟩ := v.design ha
  exact ⟨a,l,r,p,q,ha,hl,hr⟩

#print axioms actual_design
#print axioms divider_traces
end SaddleMount.Strip.Source
end
