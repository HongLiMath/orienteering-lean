import Orienteering.BandAxisRawUpdate

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}


def scan (G : DP.Graph V) : List (DP.Arc V) → Result (List (DP.Entry V))
  | [] => ⟨[DP.start G],1⟩
  | e::es =>
    let old := scan G es
    let next := expand e old.out
    let best := DP.Packed.gather next.out (DP.keys G)
    ⟨best.out,old.work+next.work+best.work+12*cells G+12⟩

omit [DecidableEq V] in
theorem scan_eq (G : DP.Graph V) (es : List (DP.Arc V)) :
    (scan G es).out = DP.table G es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [scan,ih,expand_eq,gather_eq,DP.table,DP.trim]

def rowWork (m k : Nat) := m*(k+14)+6*m+5 + (1+m*(5+(m+m)*8))+12*m+12

omit [DecidableEq V] in
theorem scan_le (cells₀ : cells G ≤ m) (cap : DP.payload arcs ≤ k) :
    (scan G arcs).work ≤ 1+arcs.length*rowWork m k := by
  induction arcs with
  | nil => simp [scan]
  | cons e es ih =>
    rw [DP.payload] at cap
    have rest : DP.payload es ≤ k := Nat.le_trans (Nat.le_add_left _ _) cap
    specialize ih rest
    have size : (DP.table G es).length ≤ m := Nat.le_trans (table_size G es) cells₀
    have grow := expand_le e (fun p h => Nat.le_trans (stored_path_size G es p h) rest) size
    have qty := Nat.le_trans (expansion_bound e (DP.table G es)) (Nat.add_le_add size size)
    have cut := Nat.mul_le_mul (Nat.le_trans (key_count G) cells₀)
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 qty) 5)
    rw [scan,List.length_cons,Nat.succ_mul es.length]
    simp only [scan_eq,DP.Packed.gather_work,expand_eq,rowWork]
    unfold rowWork at ih
    omega

def sink (G : DP.Graph V) :=
  let ps := scan G G.edges
  let ks := (List.range (G.cap+1)).map (fun j => (G.sink,j))
  let t := DP.Packed.gather ps.out ks
  (⟨t.out,ps.work+t.work+10*(G.cap+1)+6⟩ : Result _)

omit [DecidableEq V] in
theorem sink_eq (G : DP.Graph V) : (sink G).out = DP.sinkRows G := by
  simp only [sink,scan_eq,gather_eq,DP.Packed.with_node,DP.sinkRows]

def tableWork (m k x y : Nat) :=
  1+x*rowWork m k + (1+y*(5+m*8)) + 10*y+6

omit [DecidableEq V] in
theorem sink_le (cells₀ : cells G ≤ m) (cap : DP.payload G.edges ≤ k)
    (edges : G.edges.length ≤ Q) (cols : G.cap+1 ≤ T) :
    (sink G).work ≤ tableWork m k Q T := by
  have u := Nat.le_trans (scan_le cells₀ cap)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ edges) 1)
  have v := Nat.mul_le_mul cols (Nat.add_le_add_left
    (Nat.mul_le_mul_right 8 (Nat.le_trans (table_size G G.edges) cells₀)) 5)
  simp only [sink,DP.Packed.gather_work,scan_eq,List.length_map,List.length_range,tableWork]
  omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
