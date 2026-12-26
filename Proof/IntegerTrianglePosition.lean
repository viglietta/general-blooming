import IntegerTriangleCenters

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open TriangleTree.Deform Filter Topology

abbrev angle := (TriangleTree.Book.Jacket.Grid.charted I).φ

structure Aligned (f : Site I → R) (A B X Y U W : ℝ) : Prop where
  low : f (false,lowID I) = (A,0,0)
  high : f (false,highID I) = (B,0,0)
  west : f (false,westID I) = (X,Real.cos (angle I)*Y,Real.sin (angle I)*Y)
  east : f (false,eastID I) = (U,W,0)

def Preserved (P : Points I) (Y W : ℝ) : Prop :=
    ∃ s c a b x y u w : ℚ, Real.sin (angle I) = s ∧ Real.cos (angle I) = c ∧
      a < b ∧ 0 < (y:ℝ)*Y ∧ 0 < (w:ℝ)*W ∧
      P (false,lowID I) = TrianglePair.start a ∧
      P (false,highID I) = TrianglePair.start b ∧
      P (false,westID I) = inPage c s x y ∧
      P (false,eastID I) = inPage 1 0 u w

def pack (D : Points I) {a b x w : V} (p : Caps a b x w) : Points I :=
  fun j =>
    if j.2 = lowID I then if j.1 then p.c else a
    else if j.2 = highID I then if j.1 then p.d else b
    else if j.2 = westID I then if j.1 then p.y else x
    else if j.2 = eastID I then if j.1 then p.z else w
    else D j

theorem reading (D : Points I) {a b x w : V} (p : Caps a b x w) :
    let P := pack I D p
    P (false,lowID I) = a ∧ P (false,highID I) = b ∧
    P (false,westID I) = x ∧ P (false,eastID I) = w ∧
    P (true,lowID I) = p.c ∧ P (true,highID I) = p.d ∧
    P (true,westID I) = p.y ∧ P (true,eastID I) = p.z := by
  obtain ⟨u,v,t,g,h,j⟩ := cardinal I
  simp only [pack,ite_true,Bool.false_eq_true,ite_false,u.symm,v,t,g,h,j,and_self]

def markers := fixed I (fun x => (Fintype.equivFin (Site I) x).val)
  (Fin.val_injective.comp (Fintype.equivFin (Site I)).injective)

variable {A B X Y U W : ℝ} {f : Site I → R}

theorem start_positions (a : Aligned I f A B X Y U W) (ord : A < B)
    (yn : Y ≠ 0) (wn : W ≠ 0) (gen : General f) :
    ∃ P, tends I P f ∧
      (∀ᶠ i in atTop, Preserved I (P i) Y W ∧ ∀ b, Record I (P i) (center I b)) := by
  have ne : f (true,lowID I) ≠ f (true,highID I) :=
    (gen.one_to_one (markers I)).ne fun h => (cardinal I).1 (Prod.mk.inj h).2
  obtain ⟨s,c,d,b,x,y,u,w,p,hs,hc,circle,na,nb,nx,nw,nc,nd,nj,nk,v⟩ :=
    tilted_initial I ord yn wn ne (f (true,westID I)) (f (true,eastID I))
  choose q hq using fun i => Initial.unconstrained (f i)
  let D : ℕ → Points I := fun i t => q t i
  let P := fun i => pack I (D i) (p i)
  have K i := reading I (D i) (p i)
  refine ⟨P,?_,?_⟩
  · rintro ⟨l,j⟩
    obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := cardinal I
    by_cases j₁ : j = lowID I
    · subst j
      cases l
      · rw [a.low]
        simpa only [P,pack,Bool.false_eq_true,ite_true,ite_false] using na
      simpa only [P,pack,ite_true] using nc
    by_cases j₂ : j = highID I
    · subst j
      cases l
      · rw [a.high]
        simpa only [P,pack,Bool.false_eq_true,ite_true,ite_false,e₁.symm] using nb
      simpa only [P,pack,ite_true,ite_false,e₁.symm] using nd
    by_cases j₃ : j = westID I
    · subst j
      cases l
      · rw [a.west,angle,hs,hc]
        simpa only [P,pack,Bool.false_eq_true,ite_true,ite_false,e₄,e₂] using nx
      simpa only [P,pack,ite_true,ite_false,e₄,e₂] using nj
    by_cases j₄ : j = eastID I
    · subst j
      cases l
      · rw [a.east]
        simpa only [P,pack,Bool.false_eq_true,ite_true,ite_false,e₅,e₃,e₆] using nw
      simpa only [P,pack,ite_true,ite_false,e₅,e₃,e₆] using nk
    simpa only [P,pack,ite_false,j₁,j₂,j₃,j₄,D,Approx.Near] using hq (l,j)
  filter_upwards [v] with i z
  obtain ⟨t,r,h,g,cc,dd,jj,kk⟩ := K i
  exact ⟨⟨s,c,d i,b i,x i,y i,u i,w i,hs,hc,z.1,z.2.1,z.2.2.1,t,r,h,g⟩,
    centered I (p i) (hub_face circle _ _ _ _) (hub_face (by norm_num) _ _ _ _)
      z.2.2.2 t r h g cc dd jj kk⟩

#print axioms start_positions

end TriangleTree.Book.Jacket.Repaired
end
