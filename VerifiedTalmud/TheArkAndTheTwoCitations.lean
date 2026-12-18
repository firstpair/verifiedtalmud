import VerifiedTalmud.Catalog
/-! 54a:1. In Ulla’s report from 53b:17, Rabbi Matya ben Harash cites Rabbi Eliezer’s second proof for exile before asking Rabbi Shimon ben Yohai. The chamber reading belongs to the argument for Babylon. In Ulla’s exchange Rabbi Shimon ben Yohai answers Rabbi Matya with the staves passage. The flag distinguishes this reply from Rabbi Eliezer’s chamber reading without deciding the Ark’s historical location. -/
namespace Talmud.TheArkAndTheTwoCitations
open Catalog

def words : List String := ["כל", "הדרה", "מאי", "כל", "הדרה", "חדרה", "אתה", "מאי", "אתה", "אומר", "אמר", "לו", "שאני", "אומר", "ארון", "במקומו", "נגנז", "שנאמר", "ויאריכו", "הבדים", "וגו'"]

def context53bp17 : List String := ["ופליגא", "דעולא", "דאמר", "עולא", "שאל", "רבי", "מתיא", "בן", "חרש", "את", "רבי", "שמעון", "בן", "יוחאי", "ברומי", "וכי", "מאחר", "שרבי", "אליעזר", "מלמדנו", "פעם", "ראשונה", "ושניה", "ארון", "גלה", "לבבל", "ראשונה", "הא", "דאמרן", "(דברי", "הימים", "ב", "לו,", "י)", "ויביאהו", "בבלה", "עם", "כלי", "חמדת", "בית", "ה'", "שניה", "מאי", "היא", "דכתיב", "(איכה", "א,", "ו)", "ויצא", "מבת", "ציון"]
inductive Location1764 where | babylon | inPlace deriving DecidableEq
abbrev explanation1764 (staves : Bool) : Location1764 := if staves then .inPlace else .babylon
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context53bp17.drop 3).take 1 = ["עולא"]) else
  if p = «rabbi-mattia-b-heresh» then decide ((context53bp17.drop 5).take 4 = ["רבי", "מתיא", "בן", "חרש"]) else
  if p = «shimon-bar-yochai» then decide ((context53bp17.drop 10).take 4 = ["רבי", "שמעון", "בן", "יוחאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context53bp17.drop 17).take 2 = ["שרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["כל", "הדרה", "מאי", "כל", "הדרה", "חדרה"] ∧
     (words.drop 6).take 4 = ["אתה", "מאי", "אתה", "אומר"]) ∧
    (explanation1764 false = .babylon ∧ explanation1764 false ≠ explanation1764 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["ארון", "במקומו", "נגנז"] ∧
     (words.drop 17).take 4 = ["שנאמר", "ויאריכו", "הבדים", "וגו'"]) ∧
    (explanation1764 s = .inPlace ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheArkAndTheTwoCitations
