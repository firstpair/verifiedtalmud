import VerifiedTalmud.Catalog
/-! 66a:1. Compare two calendars at one fixed weekday. The festival date depends on the court’s determination of the month. Anyone can track the weekday independently. Changing the court’s determination leaves that candidate unchanged. -/
namespace Talmud.CourtDependenceOfTheWeeks
open Catalog

def words : List String := ["הרי", "הוא", "אומר", "תספור", "לך", "ספירה", "תלויה", "בבית", "דין", "יצתה", "שבת", "בראשית", "שספירתה", "בכל", "אדם"]

abbrev start156 (festival ruling weekday : Bool) := if festival then ruling else weekday

theorem textualCase (f w : Bool) :
    ((words.drop 3).take 6 = ["תספור", "לך", "ספירה", "תלויה", "בבית", "דין"]) ∧
    (start156 f true w ≠ start156 f false w ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (r w : Bool) :
    ((words.drop 9).take 6 = ["יצתה", "שבת", "בראשית", "שספירתה", "בכל", "אדם"]) ∧
    (start156 false r w = w ∧ start156 false (!r) w = w) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.CourtDependenceOfTheWeeks
