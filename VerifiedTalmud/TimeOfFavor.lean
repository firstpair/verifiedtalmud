import VerifiedTalmud.Catalog
/-! 8a:1. Time of favor. When the community prays. -/
namespace Talmud.TimeOfFavor
open Catalog

def words : List String := ["מאי", "דכתיב", "(תהלים", "סט,", "יד)", "ואני", "תפלתי", "לך", "ה'", "עת", "רצון", "אימתי", "עת", "רצון", "בשעה", "שהצבור", "מתפללין."]

abbrev favor4593 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 3 = ["אימתי", "עת", "רצון"]) ∧
    (favor4593 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["בשעה", "שהצבור", "מתפללין."]) ∧
    (favor4593 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TimeOfFavor
