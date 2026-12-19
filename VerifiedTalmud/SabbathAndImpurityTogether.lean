import VerifiedTalmud.Catalog
/-! 91b:1. Also for Sabbath. Together. -/
namespace Talmud.SabbathAndImpurityTogether
open Catalog

def words : List String := ["יוצא", "בכזית", "לענין", "שבת", "נמי", "בכזית", "הכי", "השתא", "התם", "מדאפקיה", "חוץ", "לחומת", "העזרה", "איפסיל", "ליה", "ביוצא", "אשבת", "לא", "מיחייב", "עד", "דמפיק", "ליה", "לרה\"ר", "הכא", "שבת", "וטומאה", "בהדי", "הדדי", "קאתיין:"]

abbrev together4535 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["יוצא", "בכזית", "לענין", "שבת", "נמי", "בכזית"]) ∧
    (together4535 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["הכא", "שבת", "וטומאה", "בהדי", "הדדי", "קאתיין:"]) ∧
    (together4535 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbathAndImpurityTogether
