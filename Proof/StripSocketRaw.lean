import StripSocketRim

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane lift meet cross det inner lift_dot)
open SaddleMount.ExplicitNormal (dot dot_sub dot_comm positive)
open SaddleMount.Strip.Source (explicit_scale tangentPlane carryPlanes makeSide normFactor axial lateral)
open SaddleMount.Strip (parameter fresh)
open scoped Classical
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 512

open SaddleMount.Strip (value)
open SaddlePolygon.Boundary (turn)
variable {m : ℕ} (J : SingleCut.Instance m) (i : Tile J)



open SaddleMount.Strip.Source (volume_gram)
open ShellScale (tiny_pos)
open SaddleMount.ExplicitNormal (dot_scale)


open Socket (tangent0)
open SaddleMount.Strip (value_sub value_smul)

theorem outgoing_raw {a n : Plane} {p x q : Vec} (u : value p n = 0) (v : value p a = 0)
    (f : dot (x-p) a.1 < 0) (g : value q n < 0) (h : value q a = 0) :
    value p (tangent0 a n (x-p)) = 0 ∧ value x (tangent0 a n (x-p)) = 0 ∧
      value q (tangent0 a n (x-p)) < 0 := by
  simp only [tangent0,value_sub,value_smul,u,v,h,mul_zero,sub_zero]
  rw [show value x n = dot (x-p) n.1 by rw [←val_diff,u,sub_zero],
    show value x a = dot (x-p) a.1 by rw [←val_diff,v,sub_zero],
    div_mul_cancel₀ _ f.ne,sub_self]
  exact ⟨trivial,rfl,g⟩

def tipRaw (z : Bracket) (p : Vec) :=
  if z.p = p then tangent0 z.a z.before (z.x-z.p) else tangent0 z.a z.after (z.y-z.q)

def bladeRaw (b : Blade J) (k : ℕ) :=
  if k = 0 then datum J
  else if k = 1 then tipRaw (socket J b) (label J (.inr b) 1)
  else if k+1 = sideCount J (.inr b) then tipRaw (socket J b) (label J (.inr b) 0)
  else rimRaw J (.inr b) k

def standRaw (t : DividerTree.Support (groups J)) (k : ℕ) :=
  match linked J (.inl t) k with
  | some (.inr b) => (socket J b).b
  | _ => rimRaw J (.inl t) k

def referenceSide (i : Tile J) (k : ℕ) :=
  Sum.elim (fun t => standRaw J t k) (fun b => bladeRaw J b k) i

theorem tip_signed {z : Bracket} (v : z.Valid) :
    (value z.p (tipRaw z z.p) = 0 ∧ value z.x (tipRaw z z.p) = 0 ∧ value z.q (tipRaw z z.p) < 0) ∧
    (value z.q (tipRaw z z.q) = 0 ∧ value z.y (tipRaw z z.q) = 0 ∧ value z.p (tipRaw z z.q) < 0) := by
  obtain ⟨_,_,_,_,p,_,q,_⟩ := v.entry_sign
  obtain ⟨x,_,y,_⟩ := v.exit_sign
  have ne : z.p ≠ z.q := by intro e; rw [←e,p] at q; exact lt_irrefl _ q
  simp only [tipRaw,ite_eq_right ne]
  exact ⟨outgoing_raw p v.head v.endpoints.1 q v.tail,
    outgoing_raw x v.tail v.endpoints.2.1 y v.head⟩

attribute [local irreducible] label view View.atNum sideCount

def aligned (z : Bracket) (f : ℕ → Vec) (m : ℕ) :=
  (z.p = f 0 ∧ z.q = f 1 ∧ z.x = f (m-1) ∧ z.y = f 2) ∨
  (z.q = f 0 ∧ z.p = f 1 ∧ z.y = f (m-1) ∧ z.x = f 2)

theorem origin_align {a : Plane} {f g : ℕ → Vec} {s k m : ℕ}
    (h : same (f k,f (nextId s k)) (g 0,g 1)) (z : g 0 ≠ g 1) :
    aligned (assemble a f s k g m) g m := by
  simp only [same,Prod.swap_prod_mk,Prod.mk.injEq] at h
  rcases h with ⟨e,v⟩|⟨e,v⟩
  · left;simp [assemble,e,v]
  right;simp [assemble,e,v,z.symm]

theorem blade_align (b : Blade J) :
    aligned (socket J b) (label J (.inr b)) (sideCount J (.inr b)) := by
  obtain ⟨_,hi,_,g⟩ := incidence J (.inr b) (by simp [Scheme.root])
  have z : 1 < sideCount J (.inr b) := lt_of_lt_of_le (by decide) (sizes J (.inr b)).1
  rw [blade_head] at g
  simp only [edge,zero_add,Nat.mod_eq_of_lt z,←next_mod hi] at g
  exact origin_align g (hinge J b).2.2

theorem tip_signs (b : Blade J) :
    let z := socket J b
    let f := label J (.inr b)
    let s := sideCount J (.inr b)
    (value (f 0) (tipRaw z (f 0)) = 0 ∧ value (f (s-1)) (tipRaw z (f 0)) = 0 ∧
      value (f 1) (tipRaw z (f 0)) < 0) ∧
    (value (f 1) (tipRaw z (f 1)) = 0 ∧ value (f 2) (tipRaw z (f 1)) = 0 ∧
      value (f 0) (tipRaw z (f 1)) < 0) := by
  have h := tip_signed (socket_spec J b).1
  rcases blade_align J b with ⟨u,v,w,e⟩|⟨u,v,w,e⟩
  · rw [u,v,w,e] at h;exact h
  rw [u,v,w,e] at h
  exact h.symm

theorem blade_signed (b : Blade J) {k : ℕ} (h : k < sideCount J (.inr b)) :
    Supports J (.inr b) k (bladeRaw J b k) := by
  have m := (sizes J (.inr b)).1
  obtain ⟨l,r⟩ := tip_signs J b
  unfold bladeRaw
  split
  · rename_i e
    subst k
    refine signed_edge J (.inr b) h (u:=2) (by omega) (hinge J b).1 ?_ (side_depth J b le_rfl (by omega))
    rw [successor,nextId,ite_eq_left (by omega)]
    exact (hinge J b).2.1
  split
  · rename_i e
    subst k
    refine signed_edge J (.inr b) h (u:=0) (by omega) r.1 ?_ r.2.2
    rw [successor,nextId,ite_eq_left (by omega)]
    exact r.2.1
  split
  · rename_i e
    refine signed_edge J (.inr b) h (u:=1) (by omega) ?_ ?_ l.2.2
    · rw [show k = sideCount J (.inr b)-1 by omega]; exact l.2.1
    · rw [successor,nextId,ite_eq_right (by omega)];exact l.1
  exact (rim_valid J (.inr b) h).1

theorem mounting_signed (b : Blade J) :
    Supports J (.inl (owner J b)) (sides J (.inr b)).1 (socket J b).b := by
  have h := (incidence J (.inr b) (by simp [Scheme.root])).2.1
  obtain ⟨a,c,_,l,_⟩ := (socket_spec J b).1.entry_sign
  exact signed_edge J (.inl (owner J b)) h (u:=prevId _ _) (around (sizes J _).1 h).2.1 a c l

theorem reference_signed {k : ℕ} (h : k < sideCount J i) :
    Supports J i k (referenceSide J i k) := by
  rcases i with t|b
  · change Supports J (.inl t) k (standRaw J t k)
    unfold standRaw
    split
    · rename_i b v
      rcases (linked_iff.mp v).2 with ⟨w,e⟩|⟨w,_⟩
      · change Sum.inl (β:=Blade J) (owner J b) = Sum.inl t at w
        rw [←Sum.inl.inj w,←e]
        exact mounting_signed J b
      · cases w
    exact (rim_valid J _ h).1
  exact blade_signed J b h

#print axioms reference_signed
end PairedInteger.Strip.Topology
end
