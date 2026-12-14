import Orienteering.BandWholeBill

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

def atPrice (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : List (V × V)) (l : Rat) :=
  let J := focused I x M
  let A := mark x y x y ds
  let ts := solve J x A l (zoneOf M A) ds h
  packet I x y M A (arcs ts) l

def series (I : Instance V) (x y : V) (M : V → Bool) (h m : Nat)
    (ds : List (V × V)) :=
  let J := focused I x M
  let A := mark x y x y ds
  if ds.all (zoneOf M A).inside then
    (rates J A x m).flatMap (atPrice I x y M h ds)
  else []

def table (I : Instance V) (x y : V) (M : V → Bool) (h m k : Nat) :=
  (demands I x y k).flatMap (series I x y M h m)

theorem on_disk (nd : (route x y xs).Nodup) (nn : 0 ≤ R)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    ∀ z ∈ route x y xs, disk I x (beta R) z :=
  fun _ hz => decide_eq_true (envelope_bound nd nn sm lim x (.head _) _ hz)

omit [DecidableEq V] in
theorem legal_ds (sel : Selection I a R (route x y xs) qs)
    (all : ∀ z ∈ route x y xs, M z) (A : V → Bool) :
    (requests x y qs).all (zoneOf M A).inside := by
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends x y xs)
  apply List.all_eq_true.mpr
  intro e m
  obtain ⟨f,g⟩ := request_members l r (fun p h => ends_mem (sel.mem p h)) e m
  exact Bool.and_eq_true _ _ |>.mpr ⟨all _ f,all _ g⟩

/-- No boundary or geometric window is required. The algorithm enumerates
only the short list of reversed pairs. All other parameters of the run
are determined from it and the input. -/
theorem enumerated (rp : 0 < R) (nd : (route x y xs).Nodup)
    (all : ∀ z ∈ route x y xs, M z) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ k)
    (acc : 0 < h) (m : Nat) :
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    let ws := table I x y M h m k
    ∀ l ∈ rates J B x m,
      let H := arcs (solve J x B l Z ds h)
      let E := expense J Z (Growth.run J B l).periods ds x y xs h
      Ordinary I a x y xs J B l (Transport.span I qs) (2*E) (level J B x Z ds h l) ws ∧
      Covered I a x y xs J B l H (Transport.span I qs) (2*E) ws := by
  intro J ds B Z ws l mem H E
  have pos := nonneg_rates J B x mem
  have sub : packet I x y M B H l ⊆ ws := by
    intro w mw
    refine List.mem_flatMap.mpr ⟨ds,(Band.listed I x y count).2,?_⟩
    unfold series
    dsimp only
    rw [if_pos (legal_ds sel all B)]
    exact List.mem_flatMap.mpr ⟨l,mem,mw⟩
  have leg : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨pair,ok,pay,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) leg (mark_start x y x y ds) pos (cap_bound J x) acc
  obtain ⟨⟨rows,lg,w,mw,re,le⟩,cover⟩ := rated sel all lim pair pos E ok pay
  exact ⟨⟨rows,lg,w,sub mw,re,le⟩,cover.more sub⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
