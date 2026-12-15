import VerifiedTalmud.Catalog
/-! 68b:4–6. The first flag marks the owner’s despair, the second Rabbi Yoḥanan’s view. On the reasoning ascribed to Rabbi Elazar, the fourfold and fivefold payment for selling requires a sale that took effect, which needs despair. Rabbi Yoḥanan answers that a kidnapper who sells is liable although there is no owner’s despair; so he holds liability even before despair. -/
namespace Talmud.KidnappingProvesNoDespairNeeded
open Catalog

def paragraph4 : List String := ["אמרי", "לא", "סלקא", "דעתך", "דומיא", "דטביחה", "מה", "טביחה", "דאהנו", "מעשיו", "אף", "מכירה", "דאהנו", "מעשיו", "ואי", "לפני", "יאוש", "מאי", "אהנו"]
def paragraph5 : List String := ["ודלמא", "דשמעיניה", "דאייאש", "אמרי", "לא", "סלקא", "דעתך", "דומיא", "דטביחה", "מה", "טביחה", "לאלתר", "אף", "מכירה", "לאלתר"]
def paragraph6 : List String := ["א\"ל", "ר'", "יוחנן", "גניבה", "בנפש", "תוכיח", "שאין", "יאוש", "בעלים", "וחייב", "מכלל", "דסבר", "רבי", "יוחנן", "לפני", "יאוש", "חייב"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev liableForSale (ownerDespaired followsYochanan : Bool) : Bool := ownerDespaired || followsYochanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 3 = ["דסבר", "רבי", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["ואי", "לפני", "יאוש", "מאי", "אהנו"]) ∧
    (liableForSale d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 7 = ["גניבה", "בנפש", "תוכיח", "שאין", "יאוש", "בעלים", "וחייב"]) ∧
    (liableForSale false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KidnappingProvesNoDespairNeeded
