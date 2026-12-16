import VerifiedTalmud.Catalog
/-! 69a:7. Read the passage as a report of a formula. Five words beginning with the comparison introduce the water clause before the petition. The final three words are placeholders for a person and parent. The middle word expresses kinship. Neither placeholder identifies a catalog person. -/
namespace Talmud.TheComparisonAndTheUnnamedRecipient
open Catalog

def words : List String := ["ואי", "לא", "ליתיב", "תותי", "מרזבא", "ונייתו", "מיא", "ולישדו", "עליה", "ולימרו", "כי", "היכי", "דפסקי", "הני", "מיא", "ליפסוק", "דמיה", "דפלניא", "בר", "פלניתא"]

abbrev formula113 := words.drop 10
abbrev recipient113 := words.reverse.take 3

theorem textualCase  :
    ((words.drop 9).take 6 = ["ולימרו", "כי", "היכי", "דפסקי", "הני", "מיא"] ∧
     (words.drop 15).take 2 = ["ליפסוק", "דמיה"]) ∧
    (formula113[5]? = some "ליפסוק" ∧ formula113.length = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["ליפסוק", "דמיה", "דפלניא", "בר", "פלניתא"]) ∧
    (recipient113.reverse = words.drop 17 ∧ recipient113[1]? = some "בר") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheComparisonAndTheUnnamedRecipient
