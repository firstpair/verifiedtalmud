import VerifiedTalmud.Catalog

namespace Talmud.TwoLogsDaily
open Catalog

/- SOURCE: Yoma 39a:16.
MODELING: Count one daily two-log duty and any separate additional supply. Use the two periods as described without identifying a person from the English expansion. -/

def record (days : Nat) (additional : Nat) (total : Nat) := total=2*days+additional

theorem noSupplement (days : Nat) (additional : Nat) (total : Nat) : record days additional total → (additional=0 ↔ total=2*days) := by
  unfold record at *
  grind

theorem extraDaysOfSupply (days : Nat) (additional : Nat) (total : Nat) : record days additional total → (2*(days+1)≤total ↔ 2≤additional) := by
  unfold record at *
  grind

end Talmud.TwoLogsDaily
