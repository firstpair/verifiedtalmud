import VerifiedTalmud.Catalog
/-! 36a:13–14. Food that comes through water is susceptible to impurity; food that does not, is not. The first argument marks food that came through water; the others concern sacred food and are off here. Whether the affection for sanctity counts like food that came through water: then a dry meal-offering would be susceptible. The flags mark coming through water, the affection counting, and sacred food. -/
namespace Talmud.AffectionForSanctityLikeFoodInWater
open Catalog

def paragraph13 : List String := ["א\"ר", "אלעזר", "ת\"ש", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "וגו'", "אוכל", "הבא", "במים", "הוכשר", "אוכל", "שאינו", "בא", "במים", "לא", "הוכשר"]
def paragraph14 : List String := ["אטו", "רבי", "שמעון", "בן", "לקיש", "לית", "ליה", "אוכל", "הבא", "במים", "רבי", "שמעון", "בן", "לקיש", "הכי", "קמיבעיא", "ליה", "חבת", "הקדש", "כאוכל", "הבא", "במים", "דמי", "או", "לא"]

def words : List String := paragraph13 ++ paragraph14
abbrev susceptible (comesInWater : Bool) (sanctityCounts : Bool) (sacred : Bool) : Bool := comesInWater || (sacred && sanctityCounts)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 5 = ["אטו", "רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 10 = ["אוכל", "הבא", "במים", "הוכשר", "אוכל", "שאינו", "בא", "במים", "לא", "הוכשר"]) ∧
    (susceptible true false false = true ∧ susceptible false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 8 = ["חבת", "הקדש", "כאוכל", "הבא", "במים", "דמי", "או", "לא"]) ∧
    (susceptible false c s = true ↔ (s = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.AffectionForSanctityLikeFoodInWater
