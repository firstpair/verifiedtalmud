import VerifiedTalmud.Catalog
/-! 107a:7–9. It was a beer of thirteen steepings and tasted very fine, but it caused pain at night. The recipient is written with an abbreviated title and is not linked. Rav Yosef and Rava both speak against drinking beer in the paragraph between. -/
namespace Talmud.BeerForKiddush
open Catalog

def paragraph7 : List String := ["לוי", "שדר", "ליה", "לר'", "שיכרא", "בר", "תליסר", "מגני", "טעמיה", "הוה", "בסים", "טובא", "אמר", "כגון", "זה", "ראוי", "לקדש", "עליו", "ולומר", "עליו", "כל", "שירות", "ותושבחות", "שבעולם", "בליליא", "צעריה", "אמר", "מיסרן", "ומפייס"]
def paragraph8 : List String := ["אמר", "רב", "יוסף", "אדור", "ברבים", "דלא", "אישתי", "שיכרא", "אמר", "רבא", "אישתי", "מי", "זוריון", "ולא", "אישתי", "שיכרא"]
def paragraph9 : List String := ["ואמר", "רבא", "תיהוי", "שקיותיה", "שיכרא", "מאן", "דמקדש", "אשיכרא", "רב", "אשכחיה", "רב", "הונא", "דקדיש", "אשיכרא", "אמר", "ליה", "שרי", "אבא", "למיקני", "איסתירי", "משיכרא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev fit (tastesFine painsAtNight : Bool) := tastesFine && !painsAtNight
abbrev foundBy (p : Person) : Option Person := if p = «rav» then some «rav-huna» else none

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 2 = ["לוי", "שדר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 2 = ["רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 37).take 2 = ["אמר", "רבא"]) else
  if p = «rav» then decide ((words.drop 53).take 2 = ["רב", "אשכחיה"]) else
  if p = «rav-huna» then decide ((words.drop 55).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 13).take 5 = ["כגון", "זה", "ראוי", "לקדש", "עליו"] ∧
     (words.drop 24).take 5 = ["בליליא", "צעריה", "אמר", "מיסרן", "ומפייס"]) ∧
    (fit true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 53).take 6 = ["רב", "אשכחיה", "רב", "הונא", "דקדיש", "אשיכרא"]) ∧
    (foundBy «rav» = some «rav-huna») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeerForKiddush
