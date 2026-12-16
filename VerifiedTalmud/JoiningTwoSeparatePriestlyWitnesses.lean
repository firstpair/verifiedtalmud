import VerifiedTalmud.Catalog
/-! 26b:1. Include the initial supporting witness from the preceding discussion. The pair challenging the lineage first outnumbers him and is then matched. Both positions combine the separate witnesses. The count reaches parity or better when the late contribution covers the remaining shortfall. This does not decide restoration of status. -/
namespace Talmud.JoiningTwoSeparatePriestlyWitnesses
open Catalog

def words : List String := ["ואסקיניה", "ואתו", "בי", "תרי", "ואמרי", "בן", "גרושה", "ובן", "חלוצה", "הוא", "ואחתיניה", "ואתא", "עד", "אחד", "ואמר", "ידענא", "ביה", "דכהן", "הוא", "ודכולי", "עלמא", "מצטרפין", "לעדות"]

abbrev supporting172 (early late : Nat) := early + late

theorem textualCase  :
    ((words.drop 1).take 9 = ["ואתו", "בי", "תרי", "ואמרי", "בן", "גרושה", "ובן", "חלוצה", "הוא"] ∧
     (words.drop 11).take 8 = ["ואתא", "עד", "אחד", "ואמר", "ידענא", "ביה", "דכהן", "הוא"]) ∧
    (supporting172 1 0 < 2 ∧ supporting172 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 19).take 4 = ["ודכולי", "עלמא", "מצטרפין", "לעדות"]) ∧
    (2 ≤ supporting172 a b ↔ 2-a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold supporting172
  omega

end Talmud.JoiningTwoSeparatePriestlyWitnesses
