import Orienteering.BinaryGeometryPrepPoly

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type} [DecidableEq V]
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}
variable {L : DP.Labels V} {test₀ : V → Eval Bool} {A₀ : V → Bool} {α ω : Nat}
variable {guess : Guess V} {owners : V → Eval Bool}
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (Request prepareItem)

/-- Attach the flow schedule and its allowed vertices to the tables.
The binary table can use any valid representation of each fraction. -/
def Local.packet (z : Local V) (x y : V) (p : Fraction) (i j : Nat)
    (s : Movement.Schedule V) (vs : List V) : Queries.Packet V :=
  ⟨⟨z.table,z.keep,x,s⟩,p,vs,z.edges,z.gaps,x,y,y,i,j,z.back⟩

variable {u : Local V} {req : Request V} {steps : Movement.Schedule V}

theorem Correct.plan (ok : Correct w u req)
    (e : x₀ = req.setting.x) (e₁ : x₀ = req.asQuery.plan.a) (e₂ : y₀ = req.asQuery.plan.y)
    (p : Fraction) (α ω : Nat) (s : Movement.Schedule V) (vs : List V) :
    (u.packet x₀ y₀ p α ω s vs).plan = req.asQuery.plan := by
  have d := Queries.encode_plan ok.data.size
  simp only [Queries.Packet.plan,Queries.encode,Queries.encodeInput,tables] at d
  have he : req.asQuery.plan.a = req.setting.x := e₁.symm.trans e
  simp only [Queries.Packet.plan,Local.packet,ok.gaps,ok.edges,ok.data.vertices,e,e₂]
  rw [he] at d
  exact d

theorem Correct.packet (ok : Correct w u req)
    (e : x₀ = req.setting.x) (e₁ : x₀ = req.asQuery.plan.a) (e₂ : y₀ = req.asQuery.plan.y)
    (e₃ : y₀ = req.tip) (l : α = req.start) (r : ω = req.stop)
    (v : Holds w p req.asQuery.scheme.g) (s : Movement.Follows w steps req.layout)
    (b : Forest.Flags w xs req.asQuery.scheme.base) :
    Queries.Valid w (u.packet x₀ y₀ p α ω steps xs) req := by
  have h := ok.data.size
  refine ⟨⟨⟨0,ok.data⟩,?_,e,s⟩,v,b,?_,?_,ok.plan e e₁ e₂ p α ω steps xs,?_,?_,e₃,l,r⟩
  · simp only [Local.packet,ok.keep]
    exact Forest.flags_list h _
  · simp only [Local.packet,ok.edges]
    exact (Queries.scan_edges h _).len
  · simp only [Local.packet,ok.gaps]
    intro z mem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨Nat.le_trans (List.length_filter_le ..) h,Nat.le_trans (List.length_filter_le ..) h⟩
  · simp only [Local.packet,ok.back,Queries.names,List.length_map,h]
  · simp only [Local.packet,ok.back]
    exact funext fun v => Queries.name_at v (req.data.complete v) req.restore
end Geometry

end Orienteering.Binary
