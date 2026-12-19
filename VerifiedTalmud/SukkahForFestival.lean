import VerifiedTalmud.Catalog
/-! 9a:5–6. Also. For festival. -/
namespace Talmud.SukkahForFestival
open Catalog

def paragraph5 : List String := ["ובית", "שמאי", "נמי", "מיבעי", "ליה", "להכי", "אין", "הכי", "נמי"]
def paragraph6 : List String := ["אלא", "מאי", "טעמייהו", "דבית", "שמאי", "כתיב", "קרא", "אחרינא", "(דברים", "טז,", "יג)", "חג", "הסוכות", "תעשה", "לך", "שבעת", "ימים", "סוכה", "העשויה", "לשם", "חג", "בעינן"]

def words : List String := paragraph5 ++ paragraph6
abbrev festivalPurpose5380 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ובית", "שמאי", "נמי", "מיבעי", "ליה", "להכי"]) ∧
    (festivalPurpose5380 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["סוכה", "העשויה", "לשם", "חג", "בעינן"]) ∧
    (festivalPurpose5380 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkahForFestival
