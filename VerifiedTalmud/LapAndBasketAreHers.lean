import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 78a:8–9. The first flag marks a basket held between her thighs, the second a husband who sells baskets and does not mind where they lie. Either explanation suffices. A husband does not mind the place of her lap or of her basket, so those places are hers. -/
namespace Talmud.LapAndBasketAreHers
open Catalog

def paragraph8 : List String := ["רב", "אדא", "בר", "אהבה", "אמר", "כגון", "שהיתה", "קלתה", "מונחת", "לה", "בין", "ירכותיה", "רב", "משרשיא", "בר", "רב", "דימי", "אמר", "כגון", "שהיה", "בעלה", "מוכר", "קלתות"]
def paragraph9 : List String := ["ר'", "יוחנן", "אמר", "מקום", "חיקה", "קנוי", "לה", "מקום", "קלתה", "קנוי", "לה", "אמר", "רבא", "מ\"ט", "דר'", "יוחנן", "לפי", "שאין", "אדם", "מקפיד", "לא", "על", "מקום", "חיקה", "ולא", "על", "מקום", "קלתה"]

def words : List String := paragraph8 ++ paragraph9
abbrev divorcedByThrow (basketBetweenThighs husbandSellsBaskets : Bool) := basketBetweenThighs || husbandSellsBaskets
abbrev placeHers (husbandMinds lapOrBasket : Bool) := !husbandMinds && lapOrBasket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «rava» then decide ((words.drop 34).take 2 = ["אמר", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph8.drop 0).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav-mesharshiya-b-rav-dimi» then decide ((paragraph8.drop 12).take 5 = ["רב", "משרשיא", "בר", "רב", "דימי"]) else
  false

theorem textualCase (b h : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav-mesharshiya-b-rav-dimi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["כגון", "שהיתה", "קלתה", "מונחת", "לה", "בין", "ירכותיה"]) ∧
    (divorcedByThrow b h = false ↔ (b = false ∧ h = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence  :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav-mesharshiya-b-rav-dimi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 12 = ["לפי", "שאין", "אדם", "מקפיד", "לא", "על", "מקום", "חיקה", "ולא", "על", "מקום", "קלתה"]) ∧
    (placeHers false true = true ∧ placeHers true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LapAndBasketAreHers
