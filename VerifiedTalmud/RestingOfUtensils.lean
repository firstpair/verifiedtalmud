import VerifiedTalmud.Catalog
/-! 18a:6–8. Rabba gives noise as the reason and Rav Yosef gives the resting of utensils. The flags mark whether each reason is present. The flag marks whether the utensil performs an action. Each school gives one answer for both cases. -/
namespace Talmud.RestingOfUtensils
open Catalog

def paragraph6 : List String := ["מאי", "טעמא", "אמר", "רבה", "מפני", "שמשמעת", "קול", "א\"ל", "רב", "יוסף", "ולימא", "מר", "משום", "שביתת", "כלים", "דתניא", "(שמות", "כג,", "יג)", "ובכל", "אשר", "אמרתי", "אליכם", "תשמרו", "לרבות", "שביתת", "כלים", "אלא", "אמר", "רב", "יוסף", "משום", "שביתת", "כלים"]
def paragraph7 : List String := ["והשתא", "דאמרת", "לב\"ה", "אית", "להו", "שביתת", "כלים", "דאורייתא", "גפרית", "ומוגמר", "מאי", "טעמא", "שרו", "משום", "דלא", "קעביד", "מעשה", "אונין", "של", "פשתן", "מאי", "טעמא", "שרו", "משום", "דלא", "עביד", "מעשה", "ומינח", "נייחא", "מצודת", "חיה", "ועוף", "ודגים", "דקא", "עביד", "מעשה", "מאי", "טעמא", "שרו", "התם", "נמי", "בלחי", "וקוקרי", "דלא", "קעביד", "מעשה"]
def paragraph8 : List String := ["והשתא", "דאמר", "רב", "אושעיא", "אמר", "רב", "אסי", "מאן", "תנא", "שביתת", "כלים", "דאורייתא", "ב\"ש", "היא", "ולא", "בית", "הלל", "לב\"ש", "בין", "קעביד", "מעשה", "בין", "דלא", "קעביד", "מעשה", "אסור", "לבית", "הלל", "אע\"ג", "דקעביד", "מעשה", "שרי", "והשתא", "דאמרת", "דלב\"ש", "אע\"ג", "דלא", "עביד", "מעשה", "אסור", "אי", "הכי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev concern (noise utensilRest : Bool) := noise || utensilRest
abbrev shammaiForbids (_act : Bool) := true
abbrev hillelForbids (_act : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 2 = ["אמר", "רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 1 = ["יוסף"]) else
  if p = «rav-assi» then decide ((words.drop 84).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 4).take 3 = ["מפני", "שמשמעת", "קול"] ∧
     (words.drop 12).take 3 = ["משום", "שביתת", "כלים"]) ∧
    (concern n r = false ↔ n = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 98).take 8 = ["בין", "קעביד", "מעשה", "בין", "דלא", "קעביד", "מעשה", "אסור"]) ∧
    (shammaiForbids a ≠ hillelForbids b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RestingOfUtensils
