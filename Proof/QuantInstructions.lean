import QuantProposal
import FiniteSnap

namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane TriangleTree.Deform Grid

variable {α : Type}

def instructions (g : α → V) (K : ℕ) : Tagged α → α → α → α → α → Instructions
  | .tip, _, _, _, _ => .stop
  | .fork x y l r, a, b, c, d =>
    .node (proposal (g a) (g b) (g c) (g d) (g x) (g y) K)
      (instructions g K l a x c y) (instructions g K r b x d y)

variable {e B p k K H : ℕ} {f : α → R} {g : α → V} {a b c d : α}
  {t : Tagged α} {s : Boundary}

theorem realize_instructions {ε : ℝ}
    (q : Robust e B p f g) (hd : Four.distinct (a,b,c,d))
    (ht : t.proper) (ha : t.free a) (hb : t.free b) (hc : t.free c) (he : t.free d)
    (dep : depth (t.read f) ≤ H)
    (start : Acc (budget k (marginBits B p) (B+3) H) s (Tagged.quad (lift ∘ g) a b c d))
    (n : budget k (marginBits B p) (B+3) H ≤ K) (hp : step k < ε) :
    Realizes s ε K (t.read (lift ∘ g)) (instructions g K t a b c d) := by
  induction t generalizing s a b c d H with
  | tip => exact start.2.2.2.2
  | fork x y l r L R =>
    rw [Tagged.read,depth] at dep
    cases H with
    | zero => omega
    | succ i =>
      let D := marginBits B p
      let m := B+3
      have k₀ : budget k D m (i+1) = budget k D m i + cost D m := by
        simp [budget,Nat.succ_mul,add_assoc]
      rw [k₀] at n start
      obtain ⟨ba,ca,da,cb,db,dc⟩ := hd
      obtain ⟨ne,lx,ly,rx,ry,lt,rt⟩ := ht
      obtain ⟨ax,ay,la,ra⟩ := ha
      obtain ⟨bx,by',lb,rb⟩ := hb
      obtain ⟨cx,cy,lc,rc⟩ := hc
      obtain ⟨dx,dy,ld,rd⟩ := he
      have h₁ : Four.distinct (x,a,b,c) := ⟨ax,bx,cx,ba,ca,cb⟩
      have h₂ : Four.distinct (x,a,b,d) := ⟨ax,bx,dx,ba,da,db⟩
      have h₃ : Four.distinct (y,c,d,x) := ⟨cy,dy,ne,dc,cx.symm,dx.symm⟩
      have h₄ : Four.distinct (a,x,c,y) := ⟨ax.symm,ca,ay.symm,cx,ne.symm,cy.symm⟩
      have h₅ : Four.distinct (b,x,d,y) := ⟨bx.symm,db,by'.symm,dx,ne.symm,dy.symm⟩
      obtain ⟨ok,xf,yf,hA,hB⟩ := propose_pair q h₁ h₂ h₃ start n
      have u : budget k D m i ≤ K := by omega
      have h := (step_down (show k ≤ budget k D m i by unfold budget; omega)).trans_lt hp
      exact ⟨proposal_small _ _ _ _ _ _ _,ok,point_close xf h,point_close yf h,
        L h₄ lt la lx lc ly (by omega) hA u,R h₅ rt rb rx rd ry (by omega) hB u⟩

theorem realize_grid (q : Robust (k+1) B p f g) (hd : Four.distinct (a,b,c,d))
    (ht : t.proper) (ha : t.free a) (hb : t.free b) (hc : t.free c) (he : t.free d)
    (dep : depth (t.read f) ≤ H)
    (start : Acc (allowance k B p H) s (Tagged.quad (lift ∘ g) a b c d)) :
    Realizes s (step k) (allowance k B p H) (t.read f)
      (instructions g (allowance k B p H) t a b c d) := by
  have h : step (k+2) < step (k+1) := by
    linarith only [step_pos (k+2),half_step (k+1)]
  have u := realize_instructions q hd ht ha hb hc he dep start le_rfl h
  simpa only [half_step,allowance] using Realizes.retarget u (Tagged.read_close q.close t)

#print axioms realize_grid
end SaddleMount.TrianglePair.Approx.Quant
