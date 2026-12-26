import SolverBookHingeTurn

noncomputable section
namespace TriangleTree.Book.Jacket.HingeTurn
open SaddleShell Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

variable {a b c d x y r w z s φ D t : ℝ} {P Q X Y : Point}

open Joint (Trip tip read along)
variable {E G F B : Placement} {H K : Side} {R U V W : Point}

theorem parallel (H : Side)
    (n : along H V - along H U ≠ 0) (h : line H V = line H U)
    (z : V.2.2 = U.2.2) (b : line H Q = line H Y) (d : Q.2.2 = Y.2.2) :
    ∃ x, Q = Y + (mix3 U V x - U) := by
  let x := (along H Q - along H Y)/(along H V - along H U)
  have e : along H Q - along H Y = x * (along H V - along H U) :=
    (div_mul_cancel₀ _ n).symm
  refine ⟨x,read H _ _ ?_ ?_ ?_⟩
  · simp only [line,excess] at h b
    simp [line,excess,mix3]
    linear_combination b - x*h
  · simp [mix3,z,d]; ring
  simp [along,mix3]
  unfold along at e
  linarith only [e]

theorem transfer (ξ : E.f X = G.f Y)
    (a₀ : E.f R = G.f U) (a₁ : E.f W = G.f V)
    (b₀ : F.f R = B.f U) (b₁ : F.f W = B.f V)
    (related : ∃ x, Q = Y + (mix3 U V x - U)) :
    E.f P = G.f Q ↔ F.f P = (shuttle F B X Y).f Q := by
  obtain ⟨x,rfl⟩ := related

  have m (L : Placement) :
      L.f (Y+(mix3 U V x-U)) = L.f Y+(mix3 (L.f U) (L.f V) x - L.f U) := by
    rw [triple,L.affine]
  have y : (shuttle F B X Y).f (Y+(mix3 U V x-U)) = F.f (X + (mix3 R W x-R)) := by
    change F.f X + (B.f _ - B.f Y) = _
    rw [m B,triple F,F.affine,b₀,b₁]
    abel
  have y' : G.f (Y+(mix3 U V x-U)) = E.f (X + (mix3 R W x-R)) := by
    rw [m G,triple E,E.affine,a₀,a₁,ξ]
  rw [y,y',E.injective.eq_iff,F.injective.eq_iff]

variable {n m : ℕ} {μ p : ℝ} {A : Profile n μ} {C : Profile m μ}
  {i : Fin (n+1)} {j : Fin (m+1)} {k rev : Bool}

def rear (A : Profile n μ) (C : Profile m μ) (i : Fin (n+1)) (j : Fin (m+1))
    (rev : Bool) (F B : Placement) (p : ℝ) :=
  shuttle F B (tip A i (xor rev false) p) (tip C j false p)

theorem changed (g : Joint A.E C.E (A.K i) (C.K j) μ φ k)
    (l : Spread.Matched A.K C.K i j k rev (offset μ φ))
    (e : ∀ f, A.E.f (tip A i (xor rev f) 0) = C.E.f (tip C j f 0))
    (a : ∀ f, F.f (tip A i (xor rev f) 0) = B.f (tip C j f 0))
    (p : ℝ) (Q : Point)
    (z : line (C.K j) Q = -sign k * offset μ φ * p)
    (d : Q.2.2 = p * thickness μ) :
    A.E.f P = C.E.f Q ↔ F.f P = (rear A C i j rev F B p).f Q := by
  obtain ⟨_,_,_,s⟩ := l false
  have S := Joint.trip C j false p s
  exact transfer (Joint.match_tip g l e false p) (e false) (e true) (a false) (a true)
    (parallel (C.K j) S.distinct (S.y.trans S.x.symm) (S.last.trans S.first.symm)
      (z.trans S.z.symm) (d.trans S.depth.symm))

theorem changed_seam (g : Joint A.E C.E (A.K i) (C.K j) μ φ k)
    (l : Spread.Matched A.K C.K i j k rev (offset μ φ))
    (e : ∀ f, A.E.f (tip A i (xor rev f) 0) = C.E.f (tip C j f 0))
    (a : ∀ f, F.f (tip A i (xor rev f) 0) = B.f (tip C j f 0))
    (f : Bool) (p : ℝ) :
    F.f (tip A i (xor rev f) p) = (rear A C i j rev F B p).f (tip C j f p) := by
  obtain ⟨_,_,_,s⟩ := l f
  have S := Joint.trip C j f p s
  exact (changed g l e a p _ S.z S.depth).mp (Joint.match_tip g l e f p)

#print axioms changed_seam
end TriangleTree.Book.Jacket.HingeTurn
