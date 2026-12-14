import VerifiedTalmud.Catalog
/-! 128b:2–3. The ruling as sent does not say what the father states; Abaye supplies it in the next paragraph. Abaye explains the first ruling as following Rabbi Yoḥanan ben Beroka, and Rabbi Yoḥanan’s contrary ruling as following the Rabbis. -/
namespace Talmud.CredibleAboutOneChild
open Catalog

def paragraph2 : List String := ["שלח", "ר'", "אבא", "לרב", "יוסף", "בר", "חמא", "האומר", "על", "תינוק", "בין", "הבנים", "נאמן", "ורבי", "יוחנן", "אמר", "אינו", "נאמן"]
def paragraph3 : List String := ["מאי", "קאמר", "אמר", "אביי", "הכי", "קאמר", "האומר", "על", "תינוק", "בין", "הבנים", "יירש", "כל", "נכסי", "נאמן", "כרבי", "יוחנן", "בן", "ברוקה", "ורבי", "יוחנן", "אמר", "אינו", "נאמן", "כרבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev sentTo (p : Person) : Option Person := if p = «rabbi-abba» then some «rav-yosef-b-chama» else none
abbrev credible (likeBenBeroka saysInheritAll : Bool) := likeBenBeroka && saysInheritAll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["אבא", "לרב"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 4).take 3 = ["יוסף", "בר", "חמא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 34).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 7).take 6 = ["האומר", "על", "תינוק", "בין", "הבנים", "נאמן"]) ∧
    (sentTo «rabbi-abba» = some «rav-yosef-b-chama») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 29).take 8 = ["יירש", "כל", "נכסי", "נאמן", "כרבי", "יוחנן", "בן", "ברוקה"] ∧
     (words.drop 40).take 3 = ["אינו", "נאמן", "כרבנן"]) ∧
    (credible true true = true ∧ credible false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CredibleAboutOneChild
