import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 87b:1. Abaye explains Rav’s concession concerning lost earnings before maturity.
MODEL: Assume other compensation belongs to the daughter. Aggregate earnings only for the interval covered by the report.
-/
namespace Talmud.EarningsReservation
open Catalog

def test (v : Person) (authority : Person) (earnings other father daughter : Nat) := v=«abaye» ∧ authority=«rav» ∧ father=earnings ∧ father+daughter=earnings+other

theorem recover (e o f d : Nat) (h : test «abaye» «rav» e o f d) :
    d=o ∧ (f>d ↔ o<e) := by
  simp [test,«abaye»,«rav»] at * <;> omega

theorem merge (e o f d x y : Nat) (h : test «abaye» «rav» e o f d) :
    test «abaye» «rav» (e+x) (o+y) (f+x) (d+y) := by
  simp [test,«abaye»,«rav»] at * <;> omega

end Talmud.EarningsReservation
