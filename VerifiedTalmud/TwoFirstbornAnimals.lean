import VerifiedTalmud.Catalog
/-! 61a:9. Asked. Not needed. -/
namespace Talmud.TwoFirstbornAnimals
open Catalog

def words : List String := ["אי", "הכי", "מאי", "איריא", "תרי", "אפילו", "חד", "נמי", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "חד", "דלית", "ליה", "פסידא", "אבל", "תרי", "כיון", "דנפישי", "פסידא", "לישהינהו", "עד", "דניפול", "בהו", "מומא", "וליכלינהו", "קמ\"ל"]

abbrev notNeeded5349 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "הכי", "מאי", "איריא", "תרי"]) ∧
    (notNeeded5349 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["לא", "מיבעיא", "קאמר"]) ∧
    (notNeeded5349 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFirstbornAnimals
