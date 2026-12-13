import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 74a:10. Rav Ulla bar Abba transmits Elazar via Ulla. Compare Ami's narrower treatment in 74a:11.
MODEL: After subsequent intercourse, test only the need for a bill.
-/
namespace Talmud.ThreeDefects
open Catalog

inductive Defect where
  | debt | condition | price
open Defect

def requiresBill (report : Person) (d : Defect) :=
  report = «rav-ulla-b-abba» ∨ d = price

theorem test (d : Defect) :
    (requiresBill «rav-ulla-b-abba» d ↔ requiresBill «rabbi-ammi» d) ↔ d = price := by
  simp [requiresBill, «rav-ulla-b-abba», «rabbi-ammi»]

theorem discriminant (v : Person) :
    requiresBill v condition ↔ ∀ d, requiresBill v d := by
  constructor
  · intro h
    simp [requiresBill] at h
    simp [requiresBill,h]
  · intro h; exact h condition

theorem evidence :
    requiresBill «rav-ulla-b-abba» condition ∧ ¬ requiresBill «rabbi-ammi» condition ∧
    requiresBill «rabbi-ammi» price := by
  simp [requiresBill, «rav-ulla-b-abba», «rabbi-ammi»]

end Talmud.ThreeDefects
