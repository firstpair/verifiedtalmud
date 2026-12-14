import VerifiedTalmud.Catalog
/-! 145b:6–7. The flag records that the food was in hot water before Shabbat. Otherwise it may only be rinsed, apart from the exceptions listed. The flag records that Rabbi Abba gave him aged wine. -/
namespace Talmud.SoakingAndRinsingOnShabbat
open Catalog

def paragraph6 : List String := ["מתני׳", "כל", "שבא", "בחמין", "מערב", "שבת", "שורין", "אותו", "בחמין", "בשבת", "וכל", "שלא", "בא", "בחמין", "מערב", "שבת", "מדיחין", "אותו", "בחמין", "בשבת", "חוץ", "מן", "המליח", "הישן", "(ודגים", "מלוחין", "קטנים)", "וקולייס", "האיספנין", "שהדחתן", "זו", "היא", "גמר", "מלאכתן:"]
def paragraph7 : List String := ["גמ׳", "כגון", "מאי", "אמר", "רב", "ספרא", "כגון", "תרנגולתא", "דר'", "אבא", "ואמר", "רב", "ספרא", "זימנא", "חדא", "איקלעית", "להתם", "ואוכלן", "מיניה", "ואי", "לא", "רבי", "אבא", "דאשקיין", "חמרא", "בר", "תלתא", "טרפי", "איתנסי"]

def words : List String := paragraph6 ++ paragraph7
abbrev maySoak (cookedBefore : Bool) := cookedBefore
abbrev ill (hadWine : Bool) := !hadWine

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 39).take 1 = ["ספרא"]) else
  if p = «rabbi-abba» then decide ((words.drop 43).take 1 = ["אבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 1).take 9 = ["כל", "שבא", "בחמין", "מערב", "שבת", "שורין", "אותו", "בחמין", "בשבת"] ∧
     (words.drop 10).take 10 = ["וכל", "שלא", "בא", "בחמין", "מערב", "שבת", "מדיחין", "אותו", "בחמין", "בשבת"]) ∧
    (maySoak c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 53).take 10 = ["ואי", "לא", "רבי", "אבא", "דאשקיין", "חמרא", "בר", "תלתא", "טרפי", "איתנסי"]) ∧
    (ill w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SoakingAndRinsingOnShabbat
