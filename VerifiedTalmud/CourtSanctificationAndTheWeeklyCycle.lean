import VerifiedTalmud.Catalog
/-! 78b:1. Assume the calendrical conditions apart from court sanctification are met. Hold the weekly cycle fixed and vary only the court act. -/
namespace Talmud.CourtSanctificationAndTheWeeklyCycle
open Catalog

def words : List String := ["מועדי", "ה'", "צריכין", "קידוש", "ב\"ד", "שבת", "בראשית", "אין", "צריכה", "קידוש", "ב\"ד"]

abbrev established (festival court : Bool) := !festival || court

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["מועדי", "ה'", "צריכין", "קידוש", "ב\"ד"]) ∧
    (established true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 5).take 6 = ["שבת", "בראשית", "אין", "צריכה", "קידוש", "ב\"ד"]) ∧
    ((established false c ≠ established true c) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CourtSanctificationAndTheWeeklyCycle
