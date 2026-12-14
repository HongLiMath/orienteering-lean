import Orienteering.PayloadSize

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}


open Program Growth.Param

def reading (G : Family V) (s t : V) (us : List V) :=
  visits (fun z : V × V => (readGraphs z.1 z.2 (G z.1 z.2)).work)
    (us.flatMap fun u => [(s,u),(u,t)])

def runPivots (G : Family V) (s t : V) (n : Nat) : List V → Result (List (List V))
  | [] => ⟨[],1⟩
  | u::us =>
    let left := prepared s u (G s u)
    let right := prepared u t (G u t)
    let tail := runPivots G s t n us
    let out := (left.out.map (fun p => p++[u]) ++ right.out.map (fun p => u::p)) ++ tail.out
    ⟨out,left.work+right.work+tail.work+(left.out.length+right.out.length)*(n+8)+10⟩


theorem runPivots_eq (G : Family V) (s t : V) (n : Nat) (us : List V) :
    (runPivots G s t n us).out = (fromPivots G s t n us).out ∧
    (runPivots G s t n us).work = (fromPivots G s t n us).work + reading G s t us := by
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    unfold reading at ih ⊢
    simp only [runPivots,fromPivots,ih.1,ih.2,(prepared_eq ..).1,(prepared_eq ..).2,
      answers,List.flatMap_cons,List.cons_append,List.nil_append,visits]
    exact ⟨trivial,by omega⟩

def runFamily (I : Instance V) (G : Family V) (s t : V) (B : Rat) :=
  let ps := runPivots G s t I.vertices.length (pivots I s t)
  let z := winner I s t B ps.out
  (⟨z.out,ps.work+z.work+5*I.vertices.length+4⟩ : Result (List V))


theorem runFamily_eq (I : Instance V) (D : Builder V) (s t : V) (B : Rat) :
    let G := family I D (Grid.size I)
    (runFamily I G s t B).out = algorithm I G s t B ∧
    (runFamily I G s t B).work = (evaluateFamily I G s t B).work + readWork I D s t := by
  dsimp only
  rw [← evaluateFamily_eq]
  simp only [runFamily,evaluateFamily,(runPivots_eq ..).1,(runPivots_eq ..).2,
    reading,readWork,queries]
  exact ⟨trivial,by omega⟩

end Orienteering.DP.Packed
