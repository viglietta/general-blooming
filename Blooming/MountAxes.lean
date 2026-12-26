import MountProfiles

noncomputable section
namespace SaddleMount

def Vector.cross (u v : Vector) : Vector :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def Vector.sq (u : Vector) := u.x^2 + u.y^2 + u.z^2

namespace Pair

def slope (r k A : ℝ) := (1-k*r^10)*A + k*r^10
def axisL (r A : ℝ) : Vector := ⟨-A,-1,r^10*(1-A)⟩
def axisR (r A : ℝ) : Vector := ⟨1,A,r^10*(1-A)⟩
def normalL (r k A : ℝ) : Vector := ⟨1,-slope r k A,-k⟩
def normalR (r k A : ℝ) : Vector := ⟨-slope r k A,1,k⟩

def mount (r i j A B : ℝ) (I J : Band) (test : Bool) : Pair :=
  let k := 2*r^20*i
  let l := 2*r^20*j
  ⟨i,j,k,l,slope r k A,slope r l B,
    (axisL r A).cross (normalL r k A),(axisR r B).cross (normalR r l B),
    r^20*(j^2-i^2),r^20,r^24,I,J,test⟩

variable {r i j A B k : ℝ}

theorem Small.index (S : Small r) (hi : |i| ≤ 1/r) :
    |2*r^20*i| ≤ 2*r^19 ∧ |r^20*i^2| ≤ r^18 := by
  have hr := S.pos
  constructor
  · have h := abs_prod (abs_of_pos (by positivity : 0 < 2*r^20)).le hi
    exact h.trans (by apply le_of_eq; field_simp)
  · have h := abs_prod (abs_of_pos (pow_pos hr 20)).le (abs_prod hi hi)
    rw [sq i]
    exact h.trans (by apply le_of_eq; field_simp)

structure AxisBounds (r k A : ℝ) : Prop where
  angle : |slope r k A| ≤ 3*r^29
  first : |k + r^10*(1-A)*slope r k A| ≤ 3*r^10
  second : |r^10*(1-A)-A*k| ≤ 3*r^10
  vert : 99/100 ≤ 1+A*slope r k A
  vert' : 1+A*slope r k A ≤ 2
  axis : |1+A^2+(r^10*(1-A))^2| ≤ 3

theorem Small.axisBounds (S : Small r) (hk : |k| ≤ 2*r^19)
    (ha : 0 ≤ A) (ha' : A ≤ 2*r^39) : AxisBounds r k A := by
  have hr := S.pos
  have hA : |A| ≤ 1 := by rw [abs_of_nonneg ha]; linarith only [ha',S.drop 39 0]
  have hB : |1-A| ≤ 1 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hA])
  have hK : |r^10*(1-A)| ≤ r^10 := by
    simpa using abs_prod (abs_of_pos (pow_pos hr 10)).le hB
  have h1 : |slope r k A| ≤ 3*r^29 := by
    have h := abs_prod hK hk
    unfold slope
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,ha,ha',S.drop 39 29,pow_pos hr 39]
  have h2 := abs_prod hA h1
  have h3 : |r^10*(1-A)| ≤ 1 := hK.trans (by linarith only [S.drop 10 0])
  refine ⟨h1,?_,?_,?_,?_,?_⟩
  · have h := abs_prod h3 h1
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hk,abs_le.mp h,S.drop 19 10,S.drop 29 10,pow_pos hr 10]
  · have h := abs_prod hA hk
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hK,abs_le.mp h,S.drop 19 10,pow_pos hr 10]
  · linarith only [abs_le.mp h2,S.drop 29 0]
  · linarith only [abs_le.mp h2,S.drop 29 0]
  · apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg A,sq_nonneg (r^10*(1-A))]
    · linarith only [abs_le.mp (abs_prod hA hA),abs_le.mp (abs_prod h3 h3)]

theorem mounted (S : Small r) (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r)
    (ha : 0 ≤ A) (ha' : A ≤ 2*r^39) (hb : 0 ≤ B) (hb' : B ≤ 2*r^39)
    (I J : Band) (test : Bool) :
    (mount r i j A B I J test).Design r ∧
    |(axisL r A).sq| ≤ 3 ∧ |(axisR r B).sq| ≤ 3 := by
  obtain ⟨hk,ik⟩ := S.index hi
  obtain ⟨hl,jl⟩ := S.index hj
  have a := S.axisBounds hk ha ha'
  have b := S.axisBounds hl hb hb'
  refine ⟨⟨S,rfl,rfl,hi,hj,?_,hk,hl,a.angle,b.angle,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · change |r^20*(j^2-i^2)| ≤ 2*r^18
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ik,abs_le.mp jl]
  · simp only [mount,Vector.cross,axisL,normalL]
    rw [show -1 * -(2*r^20*i) - r^10*(1-A) * -slope r (2*r^20*i) A =
        2*r^20*i + r^10*(1-A)*slope r (2*r^20*i) A by ring]
    exact a.first
  · simpa [mount,Vector.cross,axisL,normalL] using a.second
  · simpa [mount,Vector.cross,axisL,normalL,add_comm] using a.vert
  · simpa [mount,Vector.cross,axisL,normalL,add_comm] using a.vert'
  · simp only [mount,Vector.cross,axisR,normalR,mul_one]
    rw [abs_sub_comm]
    exact b.second
  · simp only [mount,Vector.cross,axisR,normalR]
    rw [show r^10*(1-B) * -slope r (2*r^20*j) B - 1*(2*r^20*j) =
      -(2*r^20*j+r^10*(1-B)*slope r (2*r^20*j) B) by ring,abs_neg]
    exact b.first
  · simp only [mount,Vector.cross,axisR,normalR,mul_neg,sub_neg_eq_add,one_mul]
    apply abs_le.mpr
    exact ⟨by linarith only [b.vert],b.vert'⟩
  · simpa [Vector.sq,axisL,add_comm] using a.axis
  · simpa [Vector.sq,axisR] using b.axis

#print axioms SaddleMount.Pair.mounted

end Pair
end SaddleMount
