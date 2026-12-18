import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21a:7–8. A true flag means the material is burned as the wick and a false flag that it only floats the wick. A true flag means some oil was added. -/
namespace Talmud.MeltedFatWithOil
open Catalog

def paragraph7 : List String := ["א\"ל", "אדמותבת", "לי", "מדרשב\"ג", "סייעינהו", "מדתנא", "קמא", "הא", "לא", "קשיא", "מעשה", "רב", "מ\"מ", "קשיא", "מאי", "לאו", "להדליק", "לא", "להקפות", "אי", "להקפות", "מ\"ט", "דת\"ק", "כולה", "רשב\"ג", "היא", "וחסורי", "מיחסרא", "והכי", "קתני", "כרך", "דבר", "שמדליקין", "בו", "ע\"ג", "דבר", "שאין", "מדליקין", "בו", "אין", "מדליקין", "בו", "בד\"א", "להדליק", "אבל", "להקפות", "מותר", "שרבן", "שמעון", "בן", "גמליאל", "אומר", "של", "בית", "אבא", "היו", "כורכין", "פתילה", "ע\"ג", "אגוז"]
def paragraph8 : List String := ["איני", "והאמר", "רב", "ברונא", "אמר", "רב", "חלב", "מהותך", "וקרבי", "דגים", "שנמוחו", "אדם", "נותן", "לתוכו", "שמן", "כל", "שהוא", "ומדליק", "הני", "מימשכי", "בעינייהו", "והני", "לא", "מימשכי", "בעינייהו", "וגזרו", "רבנן", "על", "חלב", "מהותך", "משום", "חלב", "שאינו", "מהותך", "ועל", "קרבי", "דגים", "שנמוחו", "משום", "קרבי", "דגים", "שלא", "נמוחו", "וליגזור", "נמי", "חלב", "מהותך", "וקרבי", "דגים", "שנמוחו", "שנתן", "לתוכן", "שמן", "משום", "חלב", "מהותך", "וקרבי", "דגים", "שנמוחו", "שלא", "נתן", "לתוכן", "שמן", "היא", "גופה", "גזירה", "ואנן", "ניקום", "וניגזור", "גזירה", "לגזירה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev wickUse (lighting : Bool) := !lighting
abbrev mayLight (oilAdded : Bool) := oilAdded

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 63).take 1 = ["ברונא"]) else
  if p = «rav» then decide ((words.drop 64).take 3 = ["אמר", "רב", "חלב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((paragraph7.drop 47).take 4 = ["שרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 3 = ["אבל", "להקפות", "מותר"]) ∧
    (wickUse l = true ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (o : Bool) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 71).take 7 = ["אדם", "נותן", "לתוכו", "שמן", "כל", "שהוא", "ומדליק"]) ∧
    (mayLight o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MeltedFatWithOil
