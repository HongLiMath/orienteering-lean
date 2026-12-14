import Orienteering.BinaryScanFlags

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

def encodeJob (vs : List V) (z : Group V) : Movement.Job V :=
  let a := vs.filter z.zone.allowed
  let b := vs.filter z.zone.vet
  let r := edgeList vs fun e => z.zone.near e.1 e.2
  ⟨⟨a,b,r⟩,z.qs⟩

omit [DecidableEq V] in
theorem encode_job (h : I.vertices.length ≤ k) (z : Group V) :
    Movement.Specifies k (encodeJob I.vertices z) z :=
  ⟨⟨Forest.flags_list h _,Forest.flags_list h _,scan_edges h _⟩,rfl⟩

omit [DecidableEq V] in
theorem encode_jobs (h : I.vertices.length ≤ k) (zs : List (Group V)) :
    Paired (Movement.Specifies k) (zs.map (encodeJob I.vertices)) zs := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih => exact .cons (encode_job h z) ih

def encodeLayout (vs : List V) : Layout V → Movement.Schedule V
  | .stop _ _ => .stop
  | .gap _ d => .gap (encodeLayout vs d)
  | .win _ jobs es _ _ d => .win (jobs.map (encodeJob vs)) es (encodeLayout vs d)

omit [DecidableEq V] in
theorem schedule (h : I.vertices.length ≤ k) (d : Layout V) :
    Movement.Follows k (encodeLayout I.vertices d) d := by
  induction d with
  | stop => exact .stop
  | gap _ _ ih => exact .gap ih
  | win _ jobs _ _ _ _ ih => exact .win (encode_jobs h jobs) ih

end Queries

end Orienteering.Binary
