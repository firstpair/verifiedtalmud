import VerifiedTalmud.Catalog
/-! 80b:7–8. Needs are ranked life 3, animals 2, laundry 1; for the first tanna the city’s own need goes first only when it ranks at least as high, so the lives of others precede its laundry. For Rabbi Yosei the residents’ laundry precedes even the lives of others, since going unlaundered causes suffering. -/
namespace Talmud.CityLaundryBeforeOthersLives
open Catalog

def paragraph7 : List String := ["ורמי", "דרבי", "יוסי", "אדר'", "יוסי", "מעיין", "של", "בני", "העיר", "חייהן", "וחיי", "אחרים", "חייהן", "קודמין", "לחיי", "אחרים", "בהמתם", "[ובהמת", "אחרים", "בהמתם]", "קודמת", "לבהמת", "אחרים", "כביסתן", "וכביסת", "אחרים", "כביסתן", "קודמת", "לכביסת", "אחרים", "חיי", "אחרים", "וכביסתן", "חיי", "אחרים", "קודמין", "לכביסתן"]
def paragraph8 : List String := ["רבי", "יוסי", "אומר", "כביסתן", "קודמת", "לחיי", "אחרים", "השתא", "כביסה", "אמר", "רבי", "יוסי", "יש", "בה", "צער"]

def words : List String := paragraph7 ++ paragraph8
abbrev ownUseFirst (followsYose : Bool) (ownNeed othersNeed : Nat) : Bool := followsYose || decide (ownNeed ≥ othersNeed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 4 = ["רבי", "יוסי", "אומר", "כביסתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 4 = ["חיי", "אחרים", "קודמין", "לכביסתן"]) ∧
    (ownUseFirst false 1 3 = false ∧ ownUseFirst false 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 7 = ["רבי", "יוסי", "אומר", "כביסתן", "קודמת", "לחיי", "אחרים"]) ∧
    (ownUseFirst true 1 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CityLaundryBeforeOthersLives
