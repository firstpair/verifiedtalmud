import VerifiedTalmud.Catalog
/-! 42b:6–7. The first flag marks a fine after the court’s ruling, the second the question of the offering for a false oath on a deposit. The speaker concedes that the verse exempts him from the offering, since the claim was not originally money. The first flag marks a fine after the ruling, the second the offering question. After trial the payment is money in that the recipient bequeaths it to his sons, unlike a fine; the speaker is unnamed in these paragraphs. -/
namespace Talmud.MoneyForHeirsNotForTheOffering
open Catalog

def paragraph6 : List String := ["ומודינא", "לך", "לענין", "קרבן", "שבועה", "דרחמנא", "פטריה", "מוכחש"]
def paragraph7 : List String := ["וכי", "קאמינא", "ממון", "הוי", "להורישו", "לבניו"]

def words : List String := paragraph6 ++ paragraph7
abbrev countsAsMoney (afterTrial forOffering : Bool) : Bool := afterTrial && !forOffering

theorem textualCase (t o : Bool) :
    ((words.drop 0).take 5 = ["ומודינא", "לך", "לענין", "קרבן", "שבועה"]) ∧
    (countsAsMoney t true = false ∧ countsAsMoney false o = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 8).take 6 = ["וכי", "קאמינא", "ממון", "הוי", "להורישו", "לבניו"]) ∧
    (countsAsMoney true false = true ∧ countsAsMoney true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MoneyForHeirsNotForTheOffering
