import VerifiedTalmud.Catalog
/-! 9b:9. Both assessments retain the full basket and its price. The description changes after the night’s discomfort. The second remark drops the negation while retaining the subject and the two words for engagement in Torah. -/
namespace Talmud.UllasTwoBasketsAtOnePrice
open Catalog

def words : List String := ["עולא", "איקלע", "לבבל", "חזי", "מלא", "צנא", "דתמרי", "בזוזא", "אמר", "מלא", "צנא", "דדובשא", "בזוזא", "ובבלאי", "לא", "עסקי", "באורייתא", "בליליא", "צערוהו", "אמר", "מלא", "צנא", "דסכינא", "בזוזא", "ובבלאי", "עסקי", "באורייתא"]

abbrev early298 := (words.drop 9).take 8
abbrev late298 := words.drop 20

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 9).take 4 = ["מלא", "צנא", "דדובשא", "בזוזא"] ∧
     (words.drop 20).take 4 = ["מלא", "צנא", "דסכינא", "בזוזא"]) ∧
    (early298.take 2 = late298.take 2 ∧ early298[3]? = some "בזוזא" ∧ early298[3]? = late298[3]? ∧ early298[2]? ≠ late298[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 13).take 4 = ["ובבלאי", "לא", "עסקי", "באורייתא"] ∧
     (words.drop 24).take 3 = ["ובבלאי", "עסקי", "באורייתא"]) ∧
    (early298.drop 4 = ["ובבלאי","לא","עסקי","באורייתא"] ∧ late298.drop 4 = ["ובבלאי","עסקי","באורייתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllasTwoBasketsAtOnePrice
