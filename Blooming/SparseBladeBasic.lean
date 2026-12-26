import SparseBladeDefs

noncomputable section
namespace SaddleMount.Pair
variable {p : Pair} {r H W s t m n a x y u imax jmax : ℝ} {I : Band}

theorem Scales.inside_strip (C : p.Scales H W) (a : ℝ)
    (ht : I.Contains t) {e : ℝ} (he : |e| ≤ 6*H) :
    a + p.D*I.lo - p.D/32 < a + p.D*t + e ∧
    a + p.D*t + e < a + p.D*I.hi + p.D/32 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ht.1 C.Dpos.le,abs_le.mp he,C.Hsmall,C.Dpos]
  · linarith only [mul_le_mul_of_nonneg_left ht.2 C.Dpos.le,abs_le.mp he,C.Hsmall,C.Dpos]

theorem Design.sparse_trial (D : p.Design r)
    (hs : p.A.Contains s) (ht : p.B.Contains t) (h5 : |s| ≤ 5) (h5' : |t| ≤ 5)
    {d : Errors} (hd : ∀ i, |d i| ≤ p.rad (10*r^26) i) :
    p.openL r (p.Y t d) (p.Z t d) ∧ p.openR r (p.U s d) (p.V s d) := by
  obtain ⟨_,_,_,_,hz,hw⟩ := D.trial h5 h5' hd
  have C := D.scales
  have a : |d 0| ≤ 6*(10*r^26) := hd 0
  have b : |d 1| ≤ 6*(10*r^26) := hd 1
  have c : |d 2| ≤ p.g/1000 := hd 2
  have e : |d 3| ≤ p.g/1000 := hd 3
  obtain ⟨lo,hi⟩ := C.inside_strip p.j ht a
  obtain ⟨lo',hi'⟩ := C.inside_strip p.i hs b
  refine ⟨⟨lo,hi,?_,?_⟩,⟨lo',hi',?_,?_⟩⟩
  · unfold cutL Y Z
    linarith only [abs_le.mp (abs_prod (le_refl |p.l|) a),C.lH,C.gpos,abs_le.mp c]
  · linarith only [abs_le.mp hz,D.drop 18 6,pow_pos D.pos 6]
  · linarith only [abs_le.mp hw,D.drop 18 6,pow_pos D.pos 6]
  · unfold cutR U V
    linarith only [abs_le.mp (abs_prod (le_refl |p.k|) b),C.kH,C.gpos,abs_le.mp e]

theorem Design.sparse_witness (D : p.Design r) (hm : |m| ≤ 3) (hn : |n| ≤ 3)
    (test : p.tested = true) (hs : p.A.Contains s) (ht : p.B.Contains t)
    (h5 : |s| ≤ 5) (h5' : |t| ≤ 5) :
    let R := p.chart r m n s t
    ∃ y z u w, |y-p.j| ≤ 6*p.D ∧ |u-p.i| ≤ 6*p.D ∧ p.lower y < z ∧ w < p.upper u ∧
      p.openL r y z ∧ p.openR r u w ∧ p.Lft R y z = p.Rgt R u w ∧
      (p.Lft R y z).z = p.goal s t := by
  let R := p.chart r m n s t
  have h : 10*r^18 ≤ 200*r^16 := by
    linarith only [D.drop 18 16,pow_pos D.pos 18]
  have work : ∀ d : Errors, (∀ i, |d i| ≤ p.rad (10*r^26) i) →
      p.ChartAt R s t (10*r^26) (p.Y t d) (p.Z t d) (p.U s d) (p.V s d) := by
    intro d hd
    obtain ⟨_,_,hy,hu,hz,hw⟩ := D.trial h5 h5' hd
    exact D.chart_at hm hn h5 h5' hy (hz.trans h) hu (hw.trans h)
  obtain ⟨d,hd,cl,cr,eq,goal,_⟩ := Pair.crossing D.scales test hs ht work
  obtain ⟨l,r'⟩ := D.sparse_trial hs ht h5 h5' (d := d) (fun i => (hd i).le)
  obtain ⟨hy,hu,_⟩ := D.trial h5 h5' (d := d) (fun i => (hd i).le)
  exact ⟨_,_,_,_,hy,hu,cl,cr,l,r',eq,goal⟩

theorem Design.sparse_crossing (D : p.Design r) (hm : |m| ≤ 3) (hn : |n| ≤ 3)
    (test : p.tested = true) (hs : p.A.Contains s) (ht : p.B.Contains t)
    (h5 : |s| ≤ 5) (h5' : |t| ≤ 5) :
    let R := p.chart r m n s t
    ∃ y z u w, p.openL r y z ∧ p.openR r u w ∧ p.Lft R y z = p.Rgt R u w := by
  obtain ⟨y,z,u,w,_,_,_,_,l,k,e,_⟩ := D.sparse_witness hm hn test hs ht h5 h5'
  exact ⟨y,z,u,w,l,k,e⟩

theorem Design.sparse_core_crossing (D : p.Design r) (hm : |m| ≤ 3) (hn : |n| ≤ 3)
    (test : p.tested = true) (hs : p.A.Contains s) (ht : p.B.Contains t)
    (h5 : |s| ≤ 5) (h5' : |t| ≤ 5)
    {imax jmax : ℝ} (i0 : 1 ≤ p.i) (i1 : p.i ≤ imax)
    (j0 : 1 ≤ p.j) (j1 : p.j ≤ jmax)
    {f g : Pair → Prop} (left : ∀ q, f q → p.OtherLeft q)
    (right : ∀ q, g q → p.OtherRight q) :
    let R := p.chart r m n s t
    ∃ y z u w, p.InsideLeft r jmax y z f ∧ p.InsideRight r imax u w g ∧
      p.openL r y z ∧ p.openR r u w ∧
      p.Lft R y z = p.Rgt R u w ∧ (p.Lft R y z).z = p.goal s t := by
  obtain ⟨y,z,u,w,hy,hu,l,k,a,b,e,hg⟩ := D.sparse_witness hm hn test hs ht h5 h5'
  refine ⟨y,z,u,w,⟨?_,?_,a.2.2.2,l,?_⟩,⟨?_,?_,b.2.2.1,k,?_⟩,a,b,e,hg⟩
  · linarith only [abs_le.mp hy,j0,D.Dsmall]
  · linarith only [abs_le.mp hy,j1,D.Dsmall]
  · intro q hq
    linarith only [D.left_gap (left q hq) hy,l,D.scales.Lpos]
  · linarith only [abs_le.mp hu,i0,D.Dsmall]
  · linarith only [abs_le.mp hu,i1,D.Dsmall]
  · intro q hq
    linarith only [D.right_gap (right q hq) hu,k,D.scales.Lpos]

#print axioms SaddleMount.Pair.Design.sparse_core_crossing

theorem Design.loL_lt (D : p.Design r) : p.loL < p.hiL := by
  unfold loL hiL
  linarith only [mul_le_mul_of_nonneg_left p.B.ordered D.scales.Dpos.le,D.scales.Dpos]

theorem Design.loR_lt (D : p.Design r) : p.loR < p.hiR := by
  unfold loR hiR
  linarith only [mul_le_mul_of_nonneg_left p.A.ordered D.scales.Dpos.le,D.scales.Dpos]

theorem Design.strip (D : p.Design r) (test : p.tested = true)
    (hlo : |I.lo| ≤ 4) (hhi : I.hi ≤ 4)
    (lo : a + p.D*I.lo - p.D/32 ≤ x) (hi : x ≤ a + p.D*I.hi + p.D/32) :
    |x-a| ≤ 6*p.D ∧ p.penalty I (x-a) ≤ -(p.g/64) := by
  have C := D.scales
  have dist : I.dist p.D (x-a) ≤ p.D/32 := by
    exact max_le (by linarith only [C.Dpos])
      (max_le (by linarith only [lo]) (by linarith only [hi]))
  constructor
  · apply abs_le.mpr
    constructor
    · linarith only [lo,mul_le_mul_of_nonneg_left (abs_le.mp hlo).1 C.Dpos.le,C.Dpos]
    · linarith only [hi,mul_le_mul_of_nonneg_left hhi C.Dpos.le,C.Dpos]
  · simp only [Pair.penalty,test,ite_true,Pair.g]
    linarith only [mul_le_mul_of_nonneg_left dist C.Lpos.le,mul_pos C.Lpos C.Dpos]

theorem Design.strip_height (D : p.Design r) {k v : ℝ}
    (hk : |k| ≤ 2*r^19) (hv : |v| ≤ 6*p.D) :
    |p.h| + |k*v| + p.g/64 < r^6 := by
  rw [D.D] at hv
  rw [D.g]
  linarith only [D.h,abs_prod hk hv,D.drop 18 6,D.drop 43 6,D.drop 44 6,pow_pos D.pos 6]

theorem Design.chordL (D : p.Design r) (test : p.tested = true)
    (hj0 : 1 ≤ p.j) (hj1 : p.j ≤ jmax) (hlo : |p.B.lo| ≤ 4) (hhi : p.B.hi ≤ 4)
    (lo : p.loL ≤ y) (hi : y ≤ p.hiL) :
    0 < y ∧ y < jmax+1 ∧ p.cutL y < r^6 ∧ p.lower y ≤ p.cutL y ∧
      ∀ q, p.OtherLeft q → q.lower y ≤ p.cutL y := by
  obtain ⟨near,pay⟩ := D.strip test hlo hhi lo hi
  have cut : p.lower y ≤ p.cutL y := by unfold lower cutL; linarith only [pay]
  have tall := D.strip_height D.l near
  refine ⟨by linarith only [hj0,abs_le.mp near,D.Dsmall],
    by linarith only [hj1,abs_le.mp near,D.Dsmall],?_,cut,?_⟩
  · unfold cutL
    linarith only [tall,le_abs_self p.h,le_abs_self (p.l*(y-p.j)),D.scales.gpos]
  · intro q h
    linarith only [D.left_gap h near,D.scales.Lpos,cut]

theorem Design.chordR (D : p.Design r) (test : p.tested = true)
    (hi0 : 1 ≤ p.i) (hi1 : p.i ≤ imax) (hlo : |p.A.lo| ≤ 4) (hhi : p.A.hi ≤ 4)
    (lo : p.loR ≤ u) (hi : u ≤ p.hiR) :
    0 < u ∧ u < imax+1 ∧ -(r^6) < p.cutR u ∧ p.cutR u ≤ p.upper u ∧
      ∀ q, p.OtherRight q → p.cutR u ≤ q.upper u := by
  obtain ⟨near,pay⟩ := D.strip test hlo hhi lo hi
  have cut : p.cutR u ≤ p.upper u := by unfold upper cutR; linarith only [pay]
  have tall := D.strip_height D.k near
  refine ⟨by linarith only [hi0,abs_le.mp near,D.Dsmall],
    by linarith only [hi1,abs_le.mp near,D.Dsmall],?_,cut,?_⟩
  · unfold cutR
    linarith only [tall,neg_le_abs p.h,le_abs_self (p.k*(u-p.i)),D.scales.gpos]
  · intro q h
    linarith only [D.right_gap h near,D.scales.Lpos,cut]

theorem Design.tipL_valid (D : p.Design r) (test : p.tested = true)
    (hj0 : 1 ≤ p.j) (hj1 : p.j ≤ jmax) (hlo : |p.B.lo| ≤ 4) (hhi : p.B.hi ≤ 4)
    (b : Bool) :
    let v := p.tipL b
    0 ≤ v.1 ∧ v.1 ≤ jmax+1 ∧ v.2 ≤ r^6 ∧ p.lower v.1 ≤ v.2 ∧
      ∀ q, p.OtherLeft q → q.lower v.1 ≤ v.2 := by
  have h : p.loL ≤ (p.tipL b).1 ∧ (p.tipL b).1 ≤ p.hiL := by
    cases b
    · exact ⟨le_rfl,D.loL_lt.le⟩
    · exact ⟨D.loL_lt.le,le_rfl⟩
  obtain ⟨a,b,c,d,e⟩ := D.chordL test hj0 hj1 hlo hhi h.1 h.2
  exact ⟨a.le,b.le,c.le,d,e⟩

theorem Design.tipR_valid (D : p.Design r) (test : p.tested = true)
    (hi0 : 1 ≤ p.i) (hi1 : p.i ≤ imax) (hlo : |p.A.lo| ≤ 4) (hhi : p.A.hi ≤ 4)
    (b : Bool) :
    let v := p.tipR b
    0 ≤ v.1 ∧ v.1 ≤ imax+1 ∧ -(r^6) ≤ v.2 ∧ v.2 ≤ p.upper v.1 ∧
      ∀ q, p.OtherRight q → v.2 ≤ q.upper v.1 := by
  have h : p.loR ≤ (p.tipR b).1 ∧ (p.tipR b).1 ≤ p.hiR := by
    cases b
    · exact ⟨le_rfl,D.loR_lt.le⟩
    · exact ⟨D.loR_lt.le,le_rfl⟩
  obtain ⟨a,b,c,d,e⟩ := D.chordR test hi0 hi1 hlo hhi h.1 h.2
  exact ⟨a.le,b.le,c.le,d,e⟩

#print axioms SaddleMount.Pair.Design.tipL_valid
#print axioms SaddleMount.Pair.Design.tipR_valid
end SaddleMount.Pair
