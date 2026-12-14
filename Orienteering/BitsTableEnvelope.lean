import Orienteering.BitsLandTables
import Orienteering.BitsFieldTables
import Orienteering.BitsLaneTables
namespace Orienteering.Bits

open Poly Growth Growth.Param Growth.Completion.Restricted.Series.Loops Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation Discount Refine
variable {N B L : Nat → Nat}

open Growth.Completion.Restricted.Series


open Calibration

theorem land_table_poly (cfg : Landmarks.Config) (h : Poly N) (a : Poly B) (l : Poly L) :
    Poly fun i => landTableBits cfg (N i) (B i) (L i) :=
  let sz := (h.plus (composed cfg.ticks_poly h)).plus (constant 2)
  let u := l.plus (composed (landmark_factor_poly cfg) h)
  ((composed cfg.order_poly h).plus sz).plus ((a.plus (extent_poly h l)).plus u)

theorem quantum_poly (h : Poly N) (v : Poly L) :
    Poly fun i => quantumBits (N i) (L i) :=
  (v.plus ((constant 7).plus (h.plus (constant 1)))).plus (composed Accuracy.scale_poly h)

theorem field_table_poly (cfg : Landmarks.Config) (h : Poly N) (a : Poly B) (l : Poly L) :
    Poly fun i => fieldTableBits cfg (N i) (B i) (L i) :=
  let sz := (h.plus (composed Accuracy.times_poly h)).plus (constant 2)
  ((composed cfg.table_poly h).plus sz).plus ((a.plus (extent_poly h l)).plus (quantum_poly h l))

def tableEnvelope (σ : Calibration.Choice) (n b : Nat) :=
  let cfg := Landmarks.settingFor breadth (level σ) 0
  landTableBits cfg n b ((breadth+1)+radiusBits b) +
    fieldTableBits cfg n b (radiusBits b) + laneTableBits σ n b

theorem table_envelope_poly (σ : Calibration.Choice) : Bivariate (tableEnvelope σ) := by
  intro n b u v
  let cfg := Landmarks.settingFor breadth (level σ) 0
  have r := radius_poly v
  have p := land_table_poly cfg u v ((constant (breadth+1)).plus r)
  exact (p.plus (field_table_poly cfg u v r)).plus (lane_table_poly σ u v)

end Orienteering.Bits
