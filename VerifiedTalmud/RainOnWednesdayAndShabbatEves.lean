import VerifiedTalmud.Catalog
/-! 23a:1. Particular nights. Wednesday and Shabbat eves. -/
namespace Talmud.RainOnWednesdayAndShabbatEves
open Catalog

def words : List String := ["בעתם", "בלילי", "רביעיות", "ובלילי", "שבתות"]

abbrev season3231 (night : String) : Bool := night == "Tuesday" || night == "Friday"

theorem textualCase  :
    ((words.drop 0).take 1 = ["בעתם"]) ∧
    (season3231 "Tuesday" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["בלילי", "רביעיות", "ובלילי", "שבתות"]) ∧
    (season3231 "Monday" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainOnWednesdayAndShabbatEves
