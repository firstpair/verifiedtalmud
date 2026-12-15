import VerifiedTalmud.Catalog
/-! 47b:2. Count both forms of the report marker. The passage leaves Rafram unnumbered. The elaboration follows smoothness after the preceding variant. -/
namespace Talmud.FiveReadingsOfTheWoodComparison
open Catalog

def words : List String := ["אמר", "רפרם", "האי", "ריאה", "דדמיא", "לאופתא", "טרפה", "איכא", "דאמרי", "בחזותא", "ואיכא", "דאמרי", "בגישתא", "איכא", "דאמרי", "דנפיחה", "ואיכא", "דאמרי", "דפחיזא", "ואיכא", "דאמרי", "דשיעא", "דלית", "לה", "חיתוכא", "דאוני"]

abbrev markers56 := words.count "ואיכא" + words.count "איכא"
abbrev order56 (a b : String) := words.idxOf a < words.idxOf b

theorem textualCase  :
    ((words.drop 7).take 6 = ["איכא", "דאמרי", "בחזותא", "ואיכא", "דאמרי", "בגישתא"] ∧
     (words.drop 13).take 9 = ["איכא", "דאמרי", "דנפיחה", "ואיכא", "דאמרי", "דפחיזא", "ואיכא", "דאמרי", "דשיעא"]) ∧
    (markers56 = 5 ∧ words.count "דאמרי" = markers56) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["ואיכא", "דאמרי", "דשיעא", "דלית", "לה", "חיתוכא", "דאוני"]) ∧
    (order56 "דפחיזא" "דשיעא" ∧ order56 "דשיעא" "חיתוכא" ∧ words.idxOf "חיתוכא" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveReadingsOfTheWoodComparison
