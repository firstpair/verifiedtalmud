import VerifiedTalmud.Catalog
/-! 110b:7–8. The first flag marks priests as heirs (as against recipients of a gift), the second a payment that is worthless, as leaven after Passover. If heirs, they take what is there. The flags are as before. A gift must be something; worthless leaven gives them nothing, so it does not discharge him. -/
namespace Talmud.PriestsAsHeirsOfTheConvert
open Catalog

def paragraph7 : List String := ["בעי", "רבא", "כהנים", "בגזל", "הגר", "יורשין", "הוו", "או", "מקבלי", "מתנות", "הוו"]
def paragraph8 : List String := ["למאי", "נפקא", "מינה", "כגון", "שגזל", "חמץ", "שעבר", "עליו", "הפסח", "אי", "אמרת", "יורשין", "הוו", "היינו", "האי", "דירתי", "מורית", "ואי", "אמרת", "מקבלי", "מתנות", "הוו", "מתנה", "קאמר", "רחמנא", "דניתיב", "להו", "והא", "לא", "קא", "יהיב", "להו", "מידי", "דעפרא", "בעלמא", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev dischargedByWorthless (priestsAreHeirs worthless : Bool) : Bool := priestsAreHeirs || !worthless

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 11 = ["בעי", "רבא", "כהנים", "בגזל", "הגר", "יורשין", "הוו", "או", "מקבלי", "מתנות", "הוו"]) ∧
    (dischargedByWorthless true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["מתנה", "קאמר", "רחמנא", "דניתיב", "להו"]) ∧
    (dischargedByWorthless false w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PriestsAsHeirsOfTheConvert
