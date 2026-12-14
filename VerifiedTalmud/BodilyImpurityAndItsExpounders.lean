import VerifiedTalmud.Catalog
/-! 43b:9–10. The flags mark the offerings in the plural and the impurity in the singular. Rav Yitzḥak bar Avudimi explains verses and Rav Ze’eiri baraitot. -/
namespace Talmud.BodilyImpurityAndItsExpounders
open Catalog

def paragraph9 : List String := ["ר'", "יוסי", "אומר", "הואיל", "ונאמרו", "קדשים", "בלשון", "רבים", "ונאמרה", "טומאה", "בלשון", "יחיד", "בטומאת", "הגוף", "הכתוב", "מדבר", "רבי", "אומר", "ואכל", "בטומאת", "הגוף", "הכתוב", "מדבר", "אחרים", "אמרו", "וטומאתו", "עליו", "מי", "שטומאה", "פורחת", "ממנו", "יצא", "בשר", "שאין", "טומאה", "פורחת", "ממנו"]
def paragraph10 : List String := ["אמר", "מר", "רבי", "אומר", "ואכל", "בטומאת", "הגוף", "הכתוב", "מדבר", "מאי", "משמע", "אמר", "רבא", "כל", "קרא", "דלא", "מפרש", "ליה", "רב", "יצחק", "בר", "אבודימי", "וכל", "מתניתא", "דלא", "מפרשא", "לה", "רב", "זעירי", "לא", "מיפרשא"]

def words : List String := paragraph9 ++ paragraph10
abbrev bodilyImpurity (offeringsPlural impuritySingular : Bool) := offeringsPlural && impuritySingular
def expertFor (isVerse : Bool) : Person := if isVerse then «rav-yitzhak-b-avudimi» else «zeiri»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabi» then decide ((words.drop 16).take 4 = ["רבי", "אומר", "ואכל", "בטומאת"]) else
  if p = «rava» then decide ((words.drop 48).take 3 = ["אמר", "רבא", "כל"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 55).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  if p = «zeiri» then decide ((words.drop 64).take 2 = ["רב", "זעירי"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 3).take 9 = ["הואיל", "ונאמרו", "קדשים", "בלשון", "רבים", "ונאמרה", "טומאה", "בלשון", "יחיד"]) ∧
    (bodilyImpurity p s = true ↔ (p = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 50).take 9 = ["כל", "קרא", "דלא", "מפרש", "ליה", "רב", "יצחק", "בר", "אבודימי"]) ∧
    (expertFor true = «rav-yitzhak-b-avudimi» ∧ expertFor false = «zeiri») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BodilyImpurityAndItsExpounders
