import VerifiedTalmud.Catalog
/-! 121a:17–18. Whatever will ultimately impart severe impurity needs no preparation by liquid to become susceptible to impurity. Seeds, which never impart severe impurity, need preparation by water; so too does every food that will not impart severe impurity, and only such food. -/
namespace Talmud.SevereImpurityNeedsNoPreparation
open Catalog

def paragraph17 : List String := ["הכשר", "למה", "לי", "סופו", "לטמא", "טומאה", "חמורה", "וכל", "שסופו", "לטמא", "טומאה", "חמורה", "לא", "בעי", "הכשר"]
def paragraph18 : List String := ["דתני", "דבי", "רבי", "ישמעאל", "(ויקרא", "יא,", "לח)", "וכי", "יותן", "מים", "על", "זרע", "מה", "זרעים", "שאין", "סופן", "לטמא", "טומאה", "חמורה", "צריכין", "הכשר", "אף", "כל", "שאין", "סופו", "לטמא", "טומאה", "חמורה", "צריך", "הכשר"]

def words : List String := paragraph17 ++ paragraph18
abbrev needsPreparation (endsSevere : Bool) : Bool := !endsSevere

theorem textualCase  :
    ((words.drop 7).take 8 = ["וכל", "שסופו", "לטמא", "טומאה", "חמורה", "לא", "בעי", "הכשר"]) ∧
    (needsPreparation true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 9 = ["מה", "זרעים", "שאין", "סופן", "לטמא", "טומאה", "חמורה", "צריכין", "הכשר"]) ∧
    (needsPreparation false = true ∧ (∀ s : Bool, needsPreparation s = true → s = false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevereImpurityNeedsNoPreparation
