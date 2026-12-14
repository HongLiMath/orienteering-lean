import Orienteering.BinaryScanLayout

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}
open Growth.Completion.Restricted.Series (Layout)
open Discount (Group Zone)
variable {A : V → Bool} {R : V × V → Bool} {vs : List V}
    {job : Group V} {jobs : List (Group V)} {d : Layout V} {β ρ : Rat} {a r : V}

def encodeInput (k : Nat) (r : Request V) : Movement.Input V :=
  let vs := r.data.vertices
  ⟨tables r.data 0 k,vs.filter r.keep,r.setting.x,encodeLayout vs r.layout⟩

def encode (k : Nat) (r : Request V) : Packet V :=
  let vs := r.data.vertices
  let s : Scheme V := r.asQuery.scheme
  let plan : Completion.Plan V := r.asQuery.plan
  ⟨encodeInput k r,input k s.g,vs.filter s.base,edgeList vs plan.allowed,
    plan.gaps.map (gapData vs),plan.a,r.tip,plan.y,r.start,r.stop,names vs r.restore⟩

theorem encode_input (h : req.data.vertices.length ≤ k) (d : Raw k req.data) :
    Movement.Describes k (encodeInput k req) req :=
  ⟨⟨0,tables_data d (Size.zero k) h⟩,Forest.flags_list h req.keep,rfl,schedule h req.layout⟩

theorem encode_plan (h : req.data.vertices.length ≤ k) :
    (encode k req).plan = req.asQuery.plan := by
  have e : (fun x : V × V => decide (x ∈ edgeList req.data.vertices req.asQuery.plan.allowed)) =
      (req.asQuery.plan.allowed : V × V → Bool) := by
    funext x
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((scan_edges h req.asQuery.plan.allowed).test x))
  let m := req.asQuery.plan.gaps
  have r : (m.map (gapData req.data.vertices)).map GapData.slot = m := by
    simp [Function.comp_def,gap_slot h]
  simp only [Packet.plan,encode]
  rw [r,e]
  rfl

theorem encode_valid (h : req.data.vertices.length ≤ k) (d : Raw k req.data)
    (z : Bits.Size k req.asQuery.scheme.g) : Valid k (encode k req) req := by
  refine ⟨encode_input h d,Holds.of_input z,Forest.flags_list h _,
    (scan_edges h _).len,?_,encode_plan h,?_,?_,rfl,rfl,rfl⟩
  · intro s mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨Nat.le_trans (List.length_filter_le ..) h,Nat.le_trans (List.length_filter_le ..) h⟩
  · simp only [encode,names,List.length_map,h]
  · exact funext fun x => name_at x (req.data.complete x) req.restore

end Queries

end Orienteering.Binary
