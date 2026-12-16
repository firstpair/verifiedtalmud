import VerifiedTalmud.Catalog
/-! 20b:19. For the opening view of the mishnah, later attributed to Rabbi Meir, both rental categories are excluded in the land. Complete the clause from 21a. Under the opening opinion only house rental changes, subject to the later use restrictions. -/
namespace Talmud.RegionalDifferenceInTheOpeningRentalRule
open Catalog

def words : List String := ["מתני׳", "אין", "משכירין", "להם", "בתים", "בארץ", "ישראל", "ואין", "צריך", "לומר", "שדות", "ובסוריא"]

abbrev rent139 (syria field : Bool) := syria && !field

theorem textualCase (f : Bool) :
    ((words.drop 1).take 6 = ["אין", "משכירין", "להם", "בתים", "בארץ", "ישראל"] ∧
     (words.drop 7).take 4 = ["ואין", "צריך", "לומר", "שדות"]) ∧
    (rent139 false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 7).take 5 = ["ואין", "צריך", "לומר", "שדות", "ובסוריא"]) ∧
    (rent139 true f ≠ rent139 false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RegionalDifferenceInTheOpeningRentalRule
