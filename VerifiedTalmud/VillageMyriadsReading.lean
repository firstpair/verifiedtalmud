import VerifiedTalmud.Catalog

namespace Talmud.VillageMyriadsReading
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:20.
MODELING: Use Johanan’s Hebrew sixty myriads, contrasting English 60,000. Treat the smallest village as a lower bound only, with no estimate of historical population. -/

def report (p : Person) (myriads : Nat) (villages : Nat) := p=«rabbi-yochanan-b-napacha» ∧ myriads=60 ∧ villages=10000*myriads

def scale (villages : Nat) (smallest : Nat) (total : Nat) := total≥villages*smallest

theorem decimalDifference (myriads : Nat) (villages : Nat) : report «rabbi-yochanan-b-napacha» myriads villages → villages=10*60000 := by
  unfold report at *
  grind

theorem aggregateLowerBound (myriads : Nat) (villages : Nat) (smallest : Nat) (total : Nat) : report «rabbi-yochanan-b-napacha» myriads villages → scale villages smallest total → total≥600000*smallest := by
  unfold report scale
  rintro ⟨_,h,v⟩
  rw [v,h]
  simp

end Talmud.VillageMyriadsReading
