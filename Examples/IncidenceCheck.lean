import IncidenceCore

namespace SmallLock.Incidence

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

local instance {n v t : ℕ} (w : Rows n v t) (a : Fin v × Fin t) :
    DecidableRel (pin w a) := fun i j => by unfold pin; infer_instance

def base (y : Fin 18) : Fin 10 :=
  [0,1,8,7,2,3,6,4,5,1,4,7,1,6,3,9,2,2].get y

def parent13 (i : Fin 13) : Fin 13 :=
  [0,0,1,2,3,6,7,4,9,0,9,10,10].get i

def depth13 (i : Fin 13) : Fin 13 :=
  [0,1,2,3,4,7,6,5,2,1,2,3,3].get i

def around13 (x : Fin 10) : List (Fin 13) :=
  [[0,8,9],
   [0,1,5,6,7,8],
   [1,2,11,12],
   [2,3,10,11],
   [3,4,6,5],
   [4,6,7],
   [3,4,7,8,9,10],
   [1,2,3,5],
   [0,1,12,10,9],
   [10,11,12]].get x

def along13 (y : Fin 18) : List (Fin 13) :=
  [[0,9,8],
   [0,1],
   [1,0,9,10,12],
   [1,2,3],
   [1,2],
   [2,3],
   [3,4,7],
   [3,4],
   [4,7,6],
   [5,6,7],
   [5,6],
   [5],
   [8],
   [8,9,10],
   [10,11],
   [11,10,12],
   [11],
   [12]].get y

theorem checked13 :
    Certificate rows13 10 3 0 parent13 depth13 around13 along13 base := by
  constructor <;> decide +kernel

def parent16 (i : Fin 16) : Fin 16 :=
  [0,0,1,2,3,4,5,8,9,6,11,0,11,12,13,13].get i

def depth16 (i : Fin 16) : Fin 16 :=
  [0,1,2,3,4,5,6,9,8,7,2,1,2,3,4,4].get i

def around16 (x : Fin 10) : List (Fin 16) :=
  [[0,10,11],
   [0,1,7,8,9,10],
   [2,3,14,15],
   [3,4,12,13,14],
   [5,6,8,7],
   [6,8,9],
   [4,5,6,9,10,11,12],
   [1,2,3,4,5,7],
   [0,1,2,15,13,12,11],
   [13,14,15]].get x

def along16 (y : Fin 18) : List (Fin 16) :=
  [[0,11,10],
   [0,1],
   [2,1,0,11,12,13,15],
   [1,2,3,4,5],
   [2,3],
   [3,4],
   [4,5,6,9],
   [5,6],
   [6,9,8],
   [7,8,9],
   [7,8],
   [7],
   [10],
   [10,11,12],
   [12,13,14],
   [14,13,15],
   [14],
   [15]].get y

theorem checked16 :
    Certificate rows16 16 0 0 parent16 depth16 around16 along16 base := by
  constructor <;> decide +kernel

end SmallLock.Incidence
