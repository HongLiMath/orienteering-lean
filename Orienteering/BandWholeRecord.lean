import Orienteering.BandAllTests
import Orienteering.BandFixed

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

open Program Growth.Completion.Restricted.Series.Landmarks
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

/-- The single list is independent of the multiplier and its position
in the grid. Both the raw walks and the grid in this statement are
those computed by the program. -/
def Tested (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V)
    (qs : List (V × V)) (k : Nat) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y qs
  let B := mark x y x y ds
  let Z := zoneOf M B
  let m := ticks I.vertices.length
  let ws := table I x y M (m+1) m k
  ∀ l ∈ rates J B x m,
    let H := arcs (solve J x B l Z ds (m+1))
    let E := expense J Z (Growth.run J B l).periods ds x y xs (m+1)
    Ordinary I a x y xs J B l (Transport.span I qs) (2*E) (level J B x Z ds (m+1) l) ws ∧
    Covered I a x y xs J B l H (Transport.span I qs) (2*E) ws

def Obstruction (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V) (k : Nat) :=
  AllTests I a R x y xs k ∧
  ∃ qs ∈ choices I k, requests x y qs ∈ demands I x y k ∧
    Band.Packed I a R (Scales.outside R) k (route x y xs) qs ∧
    Scales.outside R < Transport.span I qs ∧
    (Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) ∧
    Tested I a R x y xs qs k ∧
    let M := disk I x (beta R)
    let ds := requests x y qs
    let B := mark x y x y ds
    Barrier I x y xs (focused I x M) B (zoneOf M B) ds x y xs (Transport.span I qs)
      (ticks I.vertices.length) ∧
    DistanceTest I (focused I x M) a x y M qs (ticks I.vertices.length) (reward I x y xs)

theorem obstruction (fail : Deficit sc I a R x y xs) (rp : 0 < R)
    (nd : (route x y xs).Nodup) (sm : Strip.Small I a R (route x y xs))
    (lim : Strip.Limited I a R (route x y xs))
    (out : ¬ Strip.Limited I a (Scales.outside R) (route x y xs)) :
    Obstruction I a R x y xs (extra/2+1) := by
  obtain ⟨qs,mem,p,_,small,big⟩ := Scales.window_pairs rp out extra
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  exact ⟨all_tests fail rp nd sm lim,qs,mem,(Band.listed I x y p.size).2,p,small,big,
    enumerated rp nd all lim p.toSelection p.size (Nat.succ_pos _) _,
    barrier fail rp nd sm lim p.toSelection p.size small big,
    (necessary fail rp nd sm lim p.toSelection p.size small big).distance⟩

def Pending (I : Instance V) :=
  ∃ a b, a ≠ b ∧ ∃ o, (route a b o).Nodup ∧ ¬ Grid.Forward I a a b o ∧
    ∃ R, Grid.Maximum I a (Grid.pairs (route a b o)) R ∧
      AllLight I a R radiusFactor chosen.fineDepth (route a b o) ∧
      ¬ AtPath I (engine I) a b o R ∧
      ∃ x y xs i j, List.IsInfix (route x y xs) (route a b o) ∧
        Strip.Small I a R (route x y xs) ∧
        (¬ Strip.Limited I a (Scales.outside R) (route x y xs)) ∧
        (¬ Scales.CanSeparate I a R (route x y xs)) ∧
        Strip.past I a i ⊆ Strip.past I a j ∧ Strip.Inside I a i j (route x y xs) ∧
        let J := Cuts.muted I (Scales.regionMask I a i j)
        Deficit chosen J a R x y xs ∧ Obstruction J a R x y xs (extraSlots/2+1)

theorem records_or_pending (I : Instance V) :
    Program.Records I (engine I) (Grid.size I) ∨ Pending I := by
  rcases records_or_outstanding I with done|⟨a,b,ne,o,nd,back,R,rad,light,unpaid,no⟩
  · exact .inl done
  obtain ⟨x,y,xs,i,j,seg,sm,small,stuck,nest,inside,fail⟩ := unpaid
  have pos := (Grid.Maximum.guessed I rad).2
  have limited := sub_limit rad.bound seg
  exact .inr ⟨a,b,ne,o,nd,back,R,rad,light,no,x,y,xs,i,j,seg,sm,small,stuck,nest,inside,
    fail,obstruction fail pos (nd.sublist seg.sublist) (muted_small sm _) limited small⟩

theorem performance_or_pending (I : Instance V)
    (metric : ∀ x y, x ≠ y → 0 < I.d x y) (a b : V) (B : Rat) (hB : I.d a b ≤ B) :
    (length I a b (search I a b B) ≤ B ∧
      optimum I a b B ≤ 2 * reward I a b (search I a b B)) ∨ Pending I := by
  rcases records_or_pending I with done|miss
  · exact .inl (Program.main_of_records I _ _ metric (Nat.le_refl _) done a b B hB)
  exact .inr miss

end Whole

end Orienteering.Discount.Carve.Band.Boundary
