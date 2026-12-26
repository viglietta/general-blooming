import Tripod

noncomputable section
namespace FreeNet
open SaddleShell Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}

structure Cal (C : Cuts F) where
  o : C.Mark none
  y : C.Mark none
  z : C.Mark none
  fo : o.on .front
  fy : y.on .front
  fz : z.on .front
  d : ℝ
  pos : 0 < d
  yo : y.pos = (o.pos.1+d,o.pos.2.1,0)
  zo : z.pos = (o.pos.1,o.pos.2.1+d,0)

theorem calibration (C : Cuts F) : Nonempty (Cal C) := by
  let M := F.panel none
  let G := M.F.fan M.A 0
  let x := G.X 0
  let y := G.Y 0
  have h : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have hz : (x,y,0) ∈ cell M.K := ⟨h,fun k => (G.inside k 0 h).le⟩
  have hn : (x,y,0) ∉ lateral M.K := fun ⟨_,j,eq⟩ => (G.inside j 0 h).ne' eq
  obtain ⟨ε,hε,r⟩ := slice_open_of_strict hz hn
  have aux (a b : ℝ) (hp : (a,b,0) ∈ cell M.K) :
      ∃ p : C.Mark none, p.on .front ∧ p.pos = (a,b,0) :=
    ⟨⟨(a,b,0),none,⟨hp,.inl rfl⟩,.inl ⟨hp,.inl rfl⟩⟩,⟨rfl,rfl⟩,rfl⟩
  have bound (a : ℝ) : |a+ε/2-a| < ε := by rw [abs_lt]; constructor <;> linarith
  obtain ⟨o,fo,eo⟩ := aux _ _ hz
  obtain ⟨u,fu,eu⟩ := aux _ _ (r (x+ε/2) y (bound x) (by simpa using hε))
  obtain ⟨v,fv,ev⟩ := aux _ _ (r x (y+ε/2) (by simpa using hε) (bound y))
  exact ⟨o,u,v,fo,fu,fv,ε/2,by positivity,by rw [eo,eu],by rw [eo,ev]⟩

namespace Cal
variable (K : Cal C)

theorem lengths :
    sqDist K.o.home K.y.home = K.d^2 ∧ sqDist K.o.home K.z.home = K.d^2 ∧
    sqDist K.y.home K.z.home = 2*K.d^2 := by
  have h0 := K.fo.2
  simp only [Cuts.Mark.home,Model.physical,Placement.rigid,K.yo,K.zo,SaddleShell.placed,h0]
  simp only [sqDist]
  refine ⟨?_,?_,?_⟩ <;> ring

variable (f : C.Mark none → Point)
def preserves (f : C.Mark none → Point) :=
  ∀ p q, p.on .front → q.on .front → sqDist (f p) (f q) = sqDist p.home q.home

def samples (h : preserves f) : Tripod where
  o := f K.o
  y := f K.y
  z := f K.z
  d := K.d
  pos := K.pos
  oy := (h _ _ K.fo K.fy).trans K.lengths.1
  oz := (h _ _ K.fo K.fz).trans K.lengths.2.1
  yz := (h _ _ K.fy K.fz).trans K.lengths.2.2

theorem reads (h : preserves f) (p : C.Mark none) (hp : p.on .front) :
    (K.samples f h).frame.basis (f p) =
      (0,p.pos.1-K.o.pos.1,p.pos.2.1-K.o.pos.2.1) := by
  apply (K.samples f h).identifies
  all_goals
    simp only [samples,h _ _ K.fo hp,h _ _ K.fy hp,h _ _ K.fz hp,Cuts.Mark.home,
      Model.physical,Placement.rigid,K.yo,K.zo,SaddleShell.placed,K.fo.2,hp.2]
    simp only [sqDist]
    ring

end Cal
end FreeNet
