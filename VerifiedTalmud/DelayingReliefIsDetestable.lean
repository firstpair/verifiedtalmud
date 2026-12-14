import VerifiedTalmud.Catalog
/-! 16b:11. The first flag marks delaying relief, the second drinking from a bloodletter’s horn. Rav Aḥai’s case alone suffices to violate the prohibition. Drinking from the bloodletter’s horn is a second way to violate the same verse, so one avoids the prohibition only by avoiding both. -/
namespace Talmud.DelayingReliefIsDetestable
open Catalog

def words : List String := ["אמר", "רב", "אחאי", "המשהה", "את", "נקביו", "עובר", "משום", "(ויקרא", "כ,", "כה)", "לא", "תשקצו", "אמר", "רב", "ביבי", "בר", "אביי", "האי", "מאן", "דשתי", "בקרנא", "דאומנא", "קא", "עבר", "משום", "לא", "תשקצו"]

abbrev violates (delaysRelief drinksFromHorn : Bool) : Bool := delaysRelief || drinksFromHorn

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אחאי"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 13).take 5 = ["אמר", "רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 3).take 4 = ["המשהה", "את", "נקביו", "עובר"]) ∧
    (violates d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d h : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 20).take 3 = ["דשתי", "בקרנא", "דאומנא"]) ∧
    (violates d h = false ↔ d = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.DelayingReliefIsDetestable
