import VerifiedTalmud.Catalog
/-! 7a:7–8. Rav Ashi replies to Rav Aha son of Rava at 7a:6. Compare the uses described there for teruma and anointing oil. The next discussion restricts the exception to this offering among the listed cases. -/
namespace Talmud.OilAfterUseAndTheExceptionForDoubt
open Catalog

def paragraph7 : List String := ["א\"ל", "התם", "(ויקרא", "כב,", "ט)", "ומתו", "בו", "כי", "יחללוהו", "כתיב", "כיון", "דחלליה", "הא", "איתחיל", "אבל", "גבי", "שמן", "המשחה", "כתיב", "(במדבר", "ו,", "ז)", "כי", "נזר", "גו'", "אלהיו", "עליו", "שמן", "משחה", "קרייה", "רחמנא", "דאע\"ג", "דאיתא", "עליו", "לא", "איתחיל:"]
def paragraph8 : List String := ["על", "אלו", "חייבין", "על", "זדונו", "כו':", "קתני", "חוץ", "ממטמא", "מקדש", "וקדשיו", "ממאי", "מפיק", "ליה", "הכי", "קתני", "חוץ", "ממטמא", "מקדש", "וקדשיו", "שאין", "מביא", "אשם", "תלוי"]

def words : List String := paragraph7 ++ paragraph8
def context7ap6 : List String := ["תני", "רב", "חנניה", "קמיה", "דרבא", "מנין", "לכהן", "גדול", "שנטל", "משמן", "המשחה", "שעל", "ראשו", "ונתן", "על", "בני", "מעיו", "מנין", "שהוא", "חייב", "שנאמר", "(שמות", "ל,", "לב)", "על", "בשר", "אדם", "לא", "ייסך", "א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מ\"ש", "מהא", "דתניא", "כהן", "שסך", "בשמן", "של", "תרומה", "בן", "בתו", "ישראל", "מתעגל", "בו", "ואינו", "חושש"]
abbrev sacred2056 (anointing used : Bool) := anointing || !used
abbrev provisional2056 (doubt defilement : Bool) := doubt && !defilement
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((context7ap6.drop 30).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((context7ap6.drop 34).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 4 = ["כיון", "דחלליה", "הא", "איתחיל"] ∧
     (words.drop 31).take 5 = ["דאע\"ג", "דאיתא", "עליו", "לא", "איתחיל:"]) ∧
    (sacred2056 true u ≠ sacred2056 false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (d t : Bool) :
    ((words.drop 52).take 8 = ["חוץ", "ממטמא", "מקדש", "וקדשיו", "שאין", "מביא", "אשם", "תלוי"]) ∧
    (provisional2056 d t ≠ d ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.OilAfterUseAndTheExceptionForDoubt
