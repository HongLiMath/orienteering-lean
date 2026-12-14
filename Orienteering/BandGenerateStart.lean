import Orienteering.BandGenerateInputs

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

variable {A : V → Bool}

/-- Read the flag and vertex lists in parallel, once per growth run. -/
def loadRows (J : Instance V) (l : Rat) : List V → List Bool → Result (List (V × Meter.Entry V))
  | v::vs, b::bs =>
    let q := loadRows J l vs bs
    ⟨(v,⟨v,b,l*J.w v,0⟩)::q.out,7+q.work+2⟩
  | _, _ => ⟨[],1⟩

theorem load_eq (J : Instance V) (A : V → Bool) (l : Rat) (vs : List V) :
    loadRows J l vs (vs.map A) =
      walk (fun v => (⟨(v,⟨v,A v,l*J.w v,0⟩),7⟩ : Result (V × Meter.Entry V))) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons,loadRows,ih,walk]

def initial (J : Instance V) (bs : List Bool) (l : Rat) :=
  let p := loadRows J l J.vertices bs
  (⟨⟨J.vertices,J.vertices,p.out⟩,p.work+1⟩ : Result (Board V))

theorem initial_same (J : Instance V) (A : V → Bool) (l : Rat) :
    initial J (J.vertices.map A) l = firstBoard J A l := by
  rw [initial,load_eq]
  rfl

variable [DecidableEq V]

def grow (J : Instance V) (bs : List Bool) (l : Rat) : Result (Growth.Record V) :=
  let p := initial J bs l
  let r := Meter.loop J p.out (3*J.vertices.length)
  ⟨r.out,p.work+r.work+J.vertices.length+3⟩

/-- Both the record and the charged work agree. -/
theorem grow_eq (J : Instance V) (A : V → Bool) (l : Rat) :
    grow J (J.vertices.map A) l = Meter.evaluate J A l := by
  rw [grow,initial_same]
  rfl

def lookup (x : V) : List V → List Bool → Result Bool
  | v::vs, b::bs => if x = v then ⟨b,4⟩ else
      let r := lookup x vs bs
      ⟨r.out,r.work+4⟩
  | _, _ => ⟨false,1⟩

theorem lookup_bound (x : V) (vs : List V) (bs : List Bool) :
    (lookup x vs bs).work ≤ 4*vs.length+1 := by
  induction vs generalizing bs with
  | nil => simp [lookup]
  | cons v vs ih =>
    cases bs with
    | nil => simp only [lookup]; omega
    | cons b bs =>
      specialize ih bs
      rw [lookup,List.length_cons]
      split <;> dsimp only <;> omega

def predicate (I : Instance V) (bs : List Bool) (x : V) := (lookup x I.vertices bs).out

theorem predicate_eq (I : Instance V) (A : V → Bool) :
    predicate I (I.vertices.map A) = A := by
  funext x
  have m := I.complete x
  unfold predicate
  generalize I.vertices = vs at m ⊢
  induction vs with
  | nil => cases m
  | cons v vs ih =>
    rw [List.map_cons, lookup]
    split
    · next h => rw [h]
    exact ih (by simp only [List.mem_cons] at m; grind)

end Generate

end Orienteering.Discount.Carve.Band.Boundary
