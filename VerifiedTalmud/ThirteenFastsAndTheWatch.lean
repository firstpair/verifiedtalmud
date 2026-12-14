import VerifiedTalmud.Catalog
/-! 15b:4–6. Three, three and seven. The first flag marks the day before, the second selects Rabbi Yosei’s view. -/
namespace Talmud.ThirteenFastsAndTheWatch
open Catalog

def paragraph4 : List String := ["וחכמים", "אומרים", "שלש", "תעניות", "הראשונות", "אלו", "ואלו", "לא", "היו", "מתענין", "כלל", "שלש", "שניות", "אנשי", "משמר", "מתענין", "ולא", "משלימין", "ואנשי", "בית", "אב", "לא", "היו", "מתענין", "כלל", "שבע", "אחרונות", "אנשי", "משמר", "מתענין", "ומשלימין", "ואנשי", "בית", "אב", "מתענין", "ולא", "משלימין"]
def paragraph5 : List String := ["אנשי", "משמר", "מותרין", "לשתות", "יין", "בלילות", "אבל", "לא", "בימים", "ואנשי", "בית", "אב", "לא", "ביום", "ולא", "בלילה", "אנשי", "משמר", "ואנשי", "מעמד", "אסורין", "מלספר", "ומלכבס", "ובחמישי", "מותרין", "מפני", "כבוד", "השבת"]
def paragraph6 : List String := ["כל", "הכתוב", "במגילת", "תענית", "דלא", "למספד", "לפניו", "אסור", "לאחריו", "מותר", "רבי", "יוסי", "אומר", "לפניו", "ולאחריו", "אסור"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev eulogyForbidden (dayBefore yoseView : Bool) := dayBefore || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 75).take 6 = ["רבי", "יוסי", "אומר", "לפניו", "ולאחריו", "אסור"]) else
  false

theorem textualCase (first second last : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 3 = ["שלש", "תעניות", "הראשונות"] ∧
     (words.drop 11).take 2 = ["שלש", "שניות"] ∧
     (words.drop 25).take 2 = ["שבע", "אחרונות"]) ∧
    (first = 3 → second = 3 → last = 7 → first + second + last = 13) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 71).take 10 = ["לפניו", "אסור", "לאחריו", "מותר", "רבי", "יוסי", "אומר", "לפניו", "ולאחריו", "אסור"]) ∧
    (eulogyForbidden false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ThirteenFastsAndTheWatch
