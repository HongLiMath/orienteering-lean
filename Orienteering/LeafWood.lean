import Orienteering.LeafPoly
import Orienteering.CompletionPrune
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

open Completion Poly

structure Index (V : Type) where
  names : List (V × V)
  edges : Pairs V

def lookup (x : V) : List (V × V) → Result V
  | [] => ⟨x,1⟩
  | (y,z)::ls => if x=y then ⟨z,3⟩ else
      let a := lookup x ls
      ⟨a.out,a.work+3⟩

theorem lookup_bound (x : V) (ls : List (V × V)) :
    (lookup x ls).work ≤ 3*ls.length+1 := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons e ls ih =>
    obtain ⟨y,z⟩ := e
    rw [lookup,List.length_cons]
    split <;> dsimp only <;> omega

theorem lookup_map (x : V) (g : V → V) (m : x ∈ xs) :
    (lookup x (xs.map (fun v => (v,g v)))).out = g x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,lookup]
    split
    · next e => subst y; rfl
    next ne => exact ih ((List.mem_cons.mp m).resolve_left ne)

def Index.wood (b : Index V) : Wood V := ⟨fun x => (lookup x b.names).out,b.edges⟩

def join (I : Instance V) (b : Index V) (x y : V) : Result (Index V) :=
  let a := lookup x b.names
  let c := lookup y b.names
  let k := a.work+c.work+6
  if a.out=c.out then ⟨b,k⟩ else
  let t := Meter.walk (fun z =>
    let r := lookup z b.names
    ⟨(z,if r.out=c.out then a.out else r.out),r.work+4⟩) I.vertices
  ⟨⟨t.out,(x,y)::b.edges⟩,k+t.work⟩

theorem join_eq (I : Instance V) (b : Index V) (x y : V) :
    (join I b x y).out.wood = add I b.wood x y := by
  simp only [join,add,Index.wood,column_eq]
  split
  · rfl
  simp only [walk_out]
  congr 1
  funext v
  exact lookup_map v _ (I.complete v)

def addCost (n : Nat) := 3*n+1 + (3*n+1)+6 + (n*(3*n+1+4+2)+1)

theorem join_le (I : Instance V) (b : Index V) (x y : V) (hi : I.vertices.length ≤ n)
    (len : b.names.length ≤ n) :
    (join I b x y).out.names.length ≤ n ∧ (join I b x y).work ≤ addCost n := by
  have get (z : V) : (lookup z b.names).work ≤ 3*n+1 :=
    Nat.le_trans (lookup_bound z _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)
  have k := Nat.add_le_add_right (Nat.add_le_add (get x) (get y)) 6
  unfold join
  dsimp only
  split
  · exact ⟨len,Nat.le_trans k (Nat.le_add_right ..)⟩
  constructor
  · simp only [walk_out,List.length_map]; exact hi
  apply Nat.add_le_add k
  refine Nat.le_trans (walk_work _ _ ?_) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
  exact fun z _ => Nat.add_le_add_right (get z) _

def build (I : Instance V) (b : Index V) : Pairs V → Result (Index V)
  | [] => ⟨b,1⟩
  | (x,y)::es =>
    let a := join I b x y
    let c := build I a.out es
    ⟨c.out,a.work+4+c.work⟩

theorem build_eq (I : Instance V) (b : Index V) (H : Pairs V) :
    (build I b H).out.wood = scan I b.wood H := by
  induction H generalizing b with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    simp only [build,scan,ih,join_eq]

theorem build_le (I : Instance V) (b : Index V) (H : Pairs V) (hi : I.vertices.length ≤ n)
    (len : b.names.length ≤ n) :
    (build I b H).out.names.length ≤ n ∧
    (build I b H).work ≤ H.length*(addCost n+4)+1 := by
  induction H generalizing b with
  | nil => simp [build,len]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨fits,cost⟩ := join_le I b x y hi len
    obtain ⟨size,tail⟩ := ih _ fits
    refine ⟨size,?_⟩
    simp only [build,List.length_cons,Nat.succ_mul]
    omega

end Orienteering.Growth.Param.Wood.Measure
