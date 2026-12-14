import Orienteering.BandAxisInnerNetwork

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


omit [DecidableEq V] in
theorem FitsSize.move (h : FitsSize net k) (I : Instance V) (a : V) (L : DP.Labels V)
    (i j : Nat) :
    FitsSize (RouteTable.between I a L net i j) (k+2) := by
  refine ⟨Nat.add_le_add_right h.sink _,?_,?_⟩
  · rw [RouteTable.between,List.length_map]; exact Nat.le_trans h.arcs (Nat.le_add_right ..)
  intro e m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact Nat.le_trans (h.paths z mz) (Nat.le_add_right ..)

omit [DecidableEq V] in
theorem payload_size (h : ∀ e ∈ arcs, e.emit.length ≤ k) :
    DP.payload arcs ≤ arcs.length*k := by
  induction arcs with
  | nil => simp [DP.payload]
  | cons e es ih =>
    rw [DP.payload,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ m => h _ (.tail _ m))) (h _ (.head _))

def pathSize (k n : Nat) := 2*n*k*k

omit [DecidableEq V] in
theorem FitsSize.schedule (h : FitsSize net k) (n : Nat) (R : Rat) :
    DP.payload (Program.compile net n R).edges ≤ pathSize k n := by
  refine Nat.le_trans (payload_size ?_) (Nat.mul_le_mul_right _
    (Nat.le_trans (Program.schedule_size ..) (Nat.mul_le_mul_left _ h.arcs)))
  intro e m
  obtain ⟨v,hv,_,rfl⟩ := Program.pass_mem.mp (Grid.mem_pass m)
  exact h.paths v hv

omit [DecidableEq V] in
theorem sink_path (m : row₀ ∈ DP.sinkRows G) : row₀.path.length ≤ DP.payload G.edges := by
  obtain ⟨j,_,hit⟩ := List.mem_filterMap.mp m
  exact stored_path_size G _ _ (choose_sound _ _ _ hit).1

omit [DecidableEq V] in
theorem FitsSize.restored {K₀ : Program.Network (Node V m)} {D₀ : DP.Labels (Node V m)}
    (h : FitsSize K₀ k)
    (mem : xs ∈ RouteTable.originalWalks I a D₀ K₀ i j n R) :
    xs.length ≤ pathSize (k+2) n := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_trans (sink_path hp)
    ((h.move (subdivide I m) (.inl a) D₀ i j).schedule n R))

theorem path_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun N => pathSize (f N) (g N)) :=
  (((constant 2).times b).times a).times a

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
