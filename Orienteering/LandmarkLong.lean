import Orienteering.LandmarkStock

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)


def proposals (I : Instance V) (u : V) (w : Rat) (r : Settings V) (pins : List V)
    (out : Result V) (n : Nat) :=
  better I (r.frames I) pins u out ::
    (Loops.catalogAt I r.fixed r.price (100*w) (ball I u w) n).map (Proposal.mk pins)

def cut (points : List V) (n : Nat) := points.length*points.length + 2*n

def Enough (I : Instance V) (r : Settings V) (u v : V) (ys points : List V)
    (w size : Rat) (n : Nat) :=
  let qs := requests u v ys
  10000000*size + 1000*(levy I r qs (cut points n) w + I.d u v) ≤ total (metric I) qs

include ok in
theorem few_rich (data : Built I r u v xs ys out) (tp : 0 ≤ w)
    (off : ∀ a ∈ route u v ys, ¬ r.zone.vet a)
    (root : Rings r.zone [u] out.2)
    (few : Few I r (route u v ys) u (steps u v xs) (cut points n) w)
    (room : Enough I r u v ys points w size n) :
    Rich I r (route u v ys) (steps u v xs) size
      (better I (r.frames I) (route u v ys) u out) := by
  obtain ⟨good,_,long⟩ := few_gain ok data tp off root few
  exact ⟨good.anchors,good.rings,ample long room⟩

include ok in
theorem long_walks (wp : 0 < w)
    (central : ∀ z ∈ route u v xs, I.d u z ≤ w) (sites : Net I u w points)
    (room : 100*size ≤ (n:Rat)*w) (enough : Enough I r u v ys points w size n)
    (data : Built I (setting I r u w (route u v ys)) u v xs ys
      (build I (localize I r u w) u v ys)) :
    let pins := route u v ys
    let s := setting I r u w pins
    let out := build I (localize I r u w) u v ys
    ∃ y ∈ proposals I u w s pins out n, Rich I s pins (steps u v xs) size y := by
  let pins := route u v ys
  let s := setting I r u w pins
  let j := jobOf s.zone
  have vl : Valid I s x := marked_valid (valid_band ok u w) pins
  have left : u ∈ pins := .head _
  have anchor : s.fixed u := pin_fixed _ left
  have h := central_steps central
  have merged := central_merge anchor h vl.pos wp
  have test := bonus_or_pack vl.pos (Rat.le_of_lt wp) u
    (fun _ _ => merged) (central_margin r pins h wp) (cut points n)
  rcases test with few | many
  · have root := to_single _ _ _ _ _ data.second.rings
    exact ⟨_,.head _,few_rich vl data (Rat.le_of_lt wp) (fun _ m => vet_pin _ m)
      root (points := points) (n := n) few enough⟩
  obtain ⟨ts,m,len,stock⟩ := make_stock (Z := s.zone) (n := n) anchor left vl.pos wp h sites many
  exact ⟨⟨pins,ts⟩,.tail _ (List.mem_map.mpr ⟨ts,m,rfl⟩),
    stock_rich (r := s) vl.pos room len stock _⟩

end Orienteering.Discount.Landmark
