import Orienteering.BandSearchCount

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

/-- Bounds and scalar inputs are shared by all guesses in this call.
The charge for the sampling and interpolation is proved separately. -/
structure Settings (V : Type) where
  a : V
  x : V
  y : V
  g : Rat
  β : Rat
  α : Rat
  M : Nat
  U : Nat
  D : Nat
  H : Nat
  B : Nat
  K : Nat
  n : Nat
  m : Nat
  limit : Rat
  p : V → Rat

variable (s : Settings V) (I : Instance V) (w : Guess V)
open Carve.Band.Boundary

def correction :=
  I.d s.a s.y - I.d s.a s.x - (s.p s.y - s.p s.x)

def board := layout I s.g s.D s.H w.anchors (slot s.p s.x s.y s.β) s.y s.p
  (correction s I) w.steps

def sides (s : Settings V) (g : Gap.Slot V) :=
  (if g.l = s.x then [] else [g.l]) ++ (if g.r = s.y then [] else [g.r])

def plan : Completion.Plan V :=
  let gaps := (board s I w).gaps
  ⟨[],gaps,legal s.p (gaps.flatMap (sides s)) s.β,I.vertices.length,
    s.a,s.x,s.y,0,1⟩

def scheme := Carve.stock s.g (base (board s I w)) s.B s.K

def mesh := Carve.Precision.unit I.vertices.length s.M (4*s.B) s.α

def active := (guesses I s.M s.U).filter (fun w => w.fixed s.x)

def taskList := (active s I).map fun u => job I u.fixed

def trial (js : List Job) :=
  whole I w.fixed (plan s I w) (scheme s I w) (mesh s I) s.limit s.m s.n
    (Carve.Precision.rounds I.vertices.length s.m) js (board s I w)

def walksAt (js : List Job) :=
  (trial s I w js).map fun e => e.emit.tail

def routes := (active s I).flatMap fun u => walksAt s I u (taskList s I)

theorem listed (bound : Bounded s.M s.U w) (fixed : w.fixed s.x) :
    job I w.fixed ∈ taskList s I ∧ walksAt s I w (taskList s I) ⊆ routes s I := by
  have m : w ∈ active s I := List.mem_filter.mpr ⟨(guess_mem I).mpr bound,fixed⟩
  exact ⟨List.mem_map.mpr ⟨_,m,rfl⟩,fun _ h => List.mem_flatMap.mpr ⟨_,m,h⟩⟩

theorem earned (bound : Bounded s.M s.U w) (fixed : w.fixed s.x)
    (h : Meets I (plan s I w) (trial s I w (taskList s I)) zs ρ) :
    ∃ u ∈ routes s I, reward I s.x s.y zs ≤ reward I s.x s.y u ∧
      length I s.x s.y u ≤ 2*length I s.x s.y zs - (I.d s.a s.y - I.d s.a s.x) + ρ := by
  obtain ⟨e,m,u,eq,re,credit,le⟩ := h
  refine ⟨u,(listed s I w bound fixed).2 ?_,Rat.le_trans re credit,le⟩
  exact List.mem_map.mpr ⟨e,m,by rw [eq]; rfl⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
