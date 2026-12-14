import Orienteering.BinaryUnpack

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}

def readState (w : Nat) (s : Forest.Snapshot V) : Growth.State V :=
  ⟨s.roots,s.live,fun x => (s.atV x).rep,fun x => (s.atV x).fixed,
    fun x => (unpack w (s.atV x).cash).out,fun x => (unpack w (s.atV x).age).out⟩

theorem read_state {s : Forest.Snapshot V} {z : Growth.State V}
    (a : Forest.View I s z) (t : Forest.Bound w z) : readState w s = z := by
  have e : (fun x => (s.atV x).rep) = z.rep := funext fun x => (a.cell x).rep
  have f : (fun x => (s.atV x).fixed) = z.fixed := funext fun x => (a.cell x).fixed
  have c : (fun x => (unpack w (s.atV x).cash).out) = z.cash :=
    funext fun x => unpack_eq ⟨(a.cell x).cash,t.cash x⟩
  have d : (fun x => (unpack w (s.atV x).age).out) = z.age :=
    funext fun x => unpack_eq ⟨(a.cell x).age,t.age x⟩
  rw [readState,e,f,c,d,a.live,a.roots]

def readFrame (w : Nat) (u : Period V) : Frame V :=
  ⟨readState w u.before,(unpack w u.move.1).out,u.move.2⟩

theorem read_frame (d : AtPeriod I w u v) : readFrame w u = v := by
  rw [readFrame,read_state d.state d.size,unpack_eq d.move.amount,d.move.event]

theorem read_frames (d : Paired (AtPeriod I w) fs gs) : fs.map (readFrame w) = gs := by
  induction d with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,read_frame a,ih]

def readJournal (w : Nat) (f : Journal V) :=
  let t := visit (fun u : Period V => (⟨readFrame w u,(unpack w u.move.1).work+12⟩ : Eval _)) f.periods
  (⟨Growth.Record.mk t.out (readState w f.last),t.work+8⟩ : Eval _)

def journalCost (w n : Nat) := visitCost n (unpackCost w+12)+8

theorem read_journal (r : DescribesRun I w f a) (e : a.periods.length ≤ n) :
    (readJournal w f).out = a ∧ (readJournal w f).work ≤ journalCost w n := by
  constructor
  · simp only [readJournal,visit_out,read_frames r.periods,read_state r.last r.size]
  · have l := Nat.le_trans (Nat.le_of_eq r.periods.length) e
    simp only [readJournal,journalCost]
    exact Nat.add_le_add_right (visit_work (fun _ _ => Nat.add_le_add_right (unpack_work ..) _) l) _
end Mixing

end Orienteering.Binary
