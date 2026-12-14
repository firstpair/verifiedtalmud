import VerifiedTalmud.Catalog
/-! 95b:14. Both Rabbi Yitzḥak Nappaḥa’s and Rabbi Ami’s explanations remain possible targets. Rav Yosef, whom Abaye answers, is not named in the Hebrew of this paragraph. The flags mark Shmuel referring to Rabbi Yitzḥak Nappaḥa’s explanation and to its clause about one who disqualifies. Abaye shows neither is established. -/
namespace Talmud.ShmuelRuledWithRabbiYosei
open Catalog

def words : List String := ["א\"ל", "אביי", "וממאי", "דכי", "אמר", "שמואל", "הלכה", "כרבי", "יוסי", "אדרבי", "יצחק", "נפחא", "קאמר", "דלמא", "אדרבי", "אמי", "קאמר", "ואי", "נמי", "אדרבי", "יצחק", "נפחא", "ממאי", "דאפוסל"]

abbrev possibleTarget (p : Person) : Bool := if p = «rabbi-yitzhak-nappaha» then true else if p = «rabbi-ammi» then true else false
abbrev proofHolds (refersToNappaha aboutDisqualifier : Bool) := refersToNappaha && aboutDisqualifier

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["א\"ל", "אביי", "וממאי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 3 = ["הלכה", "כרבי", "יוסי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 9).take 3 = ["אדרבי", "יצחק", "נפחא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 14).take 2 = ["אדרבי", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 8 = ["אדרבי", "יצחק", "נפחא", "קאמר", "דלמא", "אדרבי", "אמי", "קאמר"]) ∧
    (possibleTarget «rabbi-yitzhak-nappaha» = true ∧ possibleTarget «rabbi-ammi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 17).take 7 = ["ואי", "נמי", "אדרבי", "יצחק", "נפחא", "ממאי", "דאפוסל"]) ∧
    (proofHolds r d = true ↔ r = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.ShmuelRuledWithRabbiYosei
