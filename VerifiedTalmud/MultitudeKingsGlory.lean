import VerifiedTalmud.Catalog
/-! 14b:17–18. Among priests. King’s glory. -/
namespace Talmud.MultitudeKingsGlory
open Catalog

def paragraph17 : List String := ["ת\"ש", "שחט", "ישראל", "וקבל", "הכהן", "נתנו", "לחבירו", "וחברו", "לחבירו"]
def paragraph18 : List String := ["התם", "נמי", "דניידי", "פורתא", "ומאי", "קמ\"ל", "(משלי", "יד,", "כח)", "ברוב", "עם", "הדרת", "מלך"]

def words : List String := paragraph17 ++ paragraph18
abbrev glory4707 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["נתנו", "לחבירו", "וחברו", "לחבירו"]) ∧
    (glory4707 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["ברוב", "עם", "הדרת", "מלך"]) ∧
    (glory4707 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MultitudeKingsGlory
