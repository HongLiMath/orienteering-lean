import Orienteering.RouteBatch
import Orienteering.TollUpdate

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


/-- For T copies of the demand vector, each block rebates at most 2T
crossings in total. Averaging then gives a single discount per block. -/
def objective (d : V × V → Rat) (bs : List (Block V)) (T : Rat) (es : List (V × V)) :=
  total d es - total (fun b => b.weight * (if load b es ≤ 2*T then load b es else 2*T)) bs

def correction (K T : Rat) (es : List (V × V)) (b : Block V) (t : Rat) :=
  b.weight * (t * (load b es - 2*T) - K * load b es)

def linear (d : V × V → Rat) (K : Rat) (ps : Prices V) (es : List (V × V)) :=
  K * total d es + total (fun p => correction K 1 es p.1 p.2) ps

def testPrice (d : V × V → Rat) (K : Rat) (bs : List (Block V)) (u : Block V → Rat)
    (T : Rat) (es : List (V × V)) :=
  K * total d es + total (fun b => correction K T es b (u b)) bs

def toll (d : V × V → Rat) (K : Rat) (ps : Prices V) (e : V × V) :=
  K * d e + total (fun p => p.1.weight * (p.2 - K) * crosses p.1 e) ps

def response (I : Instance V) (d : V × V → Rat) (qs : List (V × V))
    (n : Nat) (K : Rat) (ps : Prices V) := routeAll I (toll d K ps) n qs

section
omit [DecidableEq V]

theorem linear_toll (d : V × V → Rat) (K : Rat) (ps : Prices V) (es : List (V × V)) :
    linear d K ps es =
      total (toll d K ps) es - total (fun p => 2*p.1.weight*p.2) ps := by
  unfold linear toll
  rw [Prune.Path.add_sum,total_scale,
    swap es ps (fun e p => p.1.weight * (p.2 - K) * crosses p.1 e)]
  simp only [total_scale]
  induction ps with
  | nil => simp only [total]; grind
  | cons p ps ih =>
    simp only [total,correction,load] at ih ⊢
    grind

theorem linear_upper (d : V × V → Rat) (ok : valid K ps) (es : List (V × V)) :
    linear d K ps es ≤ K * objective d (ps.map Prod.fst) 1 es := by
  unfold linear objective
  induction ps with
  | nil => simp only [List.map_nil,total]; grind
  | cons p ps ih =>
    have bounds := ok p (.head _)
    specialize ih (fun q m => ok q (.tail _ m))
    rw [List.map_cons,total,total,correction]
    split
    · next hit =>
      have := Rat.mul_nonneg (Rat.mul_nonneg p.1.pos bounds.1)
        (show 0 ≤ 2*1 - load p.1 es by grind)
      grind
    · next miss =>
      have := Rat.mul_nonneg (Rat.mul_nonneg p.1.pos
        (show 0 ≤ K-p.2 by grind)) (show 0 ≤ load p.1 es - 2*1 by grind)
      grind

def witness (K T : Rat) (es : List (V × V)) (b : Block V) :=
  if load b es ≤ 2*T then 0 else K

theorem witness_ok (pos : 0 ≤ K) (T : Rat) (es : List (V × V)) (b : Block V) :
    0 ≤ witness K T es b ∧ witness K T es b ≤ K := by
  unfold witness; split <;> grind

theorem tested (d : V × V → Rat) (bs : List (Block V)) (K T : Rat) (es : List (V × V)) :
    testPrice d K bs (witness K T es) T es = K * objective d bs T es := by
  unfold testPrice objective
  induction bs with
  | nil => simp only [total]; grind
  | cons b bs ih =>
    rw [total,total,correction,witness]
    split <;> grind

theorem test_add (d : V × V → Rat) (K : Rat) (bs : List (Block V)) (u : Block V → Rat)
    (s t : Rat) (es ds : List (V × V)) :
    testPrice d K bs u (s+t) (es ++ ds) =
      testPrice d K bs u s es + testPrice d K bs u t ds := by
  unfold testPrice
  rw [total_append]
  induction bs with
  | nil => simp only [total]; grind
  | cons b bs ih =>
    simp only [total,correction,load,total_append] at ih ⊢
    grind

end

theorem best_reply (I : Instance V) (d : V × V → Rat) (K : Rat) (ok : valid K ps)
    (r : Routes n qs ds) :
    linear d K ps (response I d qs n K ps) ≤ K * objective d (ps.map Prod.fst) 1 ds := by
  refine Rat.le_trans ?_ (linear_upper d ok ds)
  rw [linear_toll,linear_toll,response]
  have := route_min I (toll d K ps) r
  grind

end Orienteering.Discount
