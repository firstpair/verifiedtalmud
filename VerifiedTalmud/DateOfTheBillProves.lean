import VerifiedTalmud.Catalog
/-! 72a:18–19. Rav Huna and Rav Naḥman visit the ailing Rabba bar Avuh, and Rav Huna has Rav Naḥman put the question. Rabbi Yosei holds that the date written in a document shows when it takes effect. Rabbi Yosei is taken as ben Ḥalafta, the tanna of this rule. -/
namespace Talmud.DateOfTheBillProves
open Catalog

def paragraph18 : List String := ["והא", "רבה", "בר", "אבוה", "חלש", "עול", "לגביה", "רב", "הונא", "ורב", "נחמן", "א\"ל", "רב", "הונא", "לר\"נ", "בעי", "מיניה", "מרבה", "בר", "אבוה", "הלכה", "כרבי", "יוסי", "או", "אין", "הלכה", "א\"ל", "טעמא", "דרבי", "יוסי", "לא", "ידענא", "הלכה", "איבעי", "מיניה", "א\"ל", "את", "בעי", "מיניה", "הלכה", "וטעמיה", "דרבי", "יוסי", "אנא", "אמינא", "לך"]
def paragraph19 : List String := ["בעי", "מיניה", "א\"ל", "הכי", "אמר", "רב", "הלכה", "כרבי", "יוסי", "לבתר", "דנפק", "א\"ל", "היינו", "טעמא", "דרבי", "יוסי", "דקסבר", "זמנו", "של", "שטר", "מוכיח", "עליו", "אלא", "מספקא", "ליה"]

def words : List String := paragraph18 ++ paragraph19
abbrev asked (p : Person) : Option Person := if p = «rav-nachman-b-yaakov» then some «rabbah-b-avuha» else none
abbrev rulingOf (p : Person) : Option Person := if p = «rav» then some «rabbi-yose-b-chalafta» else none
abbrev takesEffectFromDate (dated likeYose : Bool) := dated && likeYose

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 1).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["ורב", "נחמן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["כרבי", "יוסי"]) else
  if p = «rav» then decide ((words.drop 50).take 3 = ["אמר", "רב", "הלכה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 11 = ["בעי", "מיניה", "מרבה", "בר", "אבוה", "הלכה", "כרבי", "יוסי", "או", "אין", "הלכה"]) ∧
    (asked «rav-nachman-b-yaakov» = some «rabbah-b-avuha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 6 = ["הכי", "אמר", "רב", "הלכה", "כרבי", "יוסי"] ∧
     (words.drop 63).take 5 = ["זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧
    (rulingOf «rav» = some «rabbi-yose-b-chalafta» ∧ takesEffectFromDate true true = true ∧ takesEffectFromDate true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DateOfTheBillProves
