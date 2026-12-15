import VerifiedTalmud.Catalog
/-! 87b:5–9. The restrictive reading exempts a witnessed payment. The reply treats that case as obvious and explains why the unwitnessed case was mentioned. Compare two ways to leave a balance of eighty from a written hundred. The prior dilemma about tiny installments remains unresolved. -/
namespace Talmud.PartialPaymentAndTheUnwitnessedClause
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "פוגמת", "כתובתה", "בעדים", "מהו", "אם", "איתא", "דפרעה", "בעדים", "הוה", "פרע", "לה", "או", "דלמא", "איתרמויי", "איתרמי", "ליה"]
def paragraph6 : List String := ["ת\"ש", "כל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "ואלו", "נשבעין", "ונוטלין", "השכיר", "והנגזל", "והנחבל", "ושכנגדו", "חשוד", "על", "השבועה", "וחנוני", "על", "פנקסו", "והפוגם", "שטרו", "שלא", "בעדים", "שלא", "בעדים", "אין", "בעדים", "לא"]
def paragraph7 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "בעדים", "דודאי", "צריכה", "שבועה", "אבל", "שלא", "בעדים", "אימא", "תיהוי", "כמשיב", "אבידה", "ותשקול", "בלא", "שבועה", "קמ\"ל"]
def paragraph8 : List String := ["איבעיא", "להו", "הפוגמת", "כתובתה", "פחות", "פחות", "משוה", "פרוטה", "מהו", "מי", "אמרינן", "כיון", "דקא", "דייקא", "כולי", "האי", "קושטא", "קא", "אמרה", "או", "דלמא", "איערומי", "קא", "מערמא", "תיקו"]
def paragraph9 : List String := ["איבעיא", "להו", "פוחתת", "כתובתה", "מהו", "מי", "אמרינן", "היינו", "פוגמת", "או", "דלמא", "פוגמת", "מודיא", "במקצת", "הא", "לא", "קא", "מודיא", "במקצת"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev oath (exclusiveReading witnessed : Bool) := !exclusiveReading || !witnessed
abbrev admitsPart (lowerAmount admitsReceipt : Bool) := admitsReceipt && !lowerAmount

theorem textualCase (w : Bool) :
    ((words.drop 42).take 5 = ["שלא", "בעדים", "אין", "בעדים", "לא"] ∧
     (words.drop 50).take 6 = ["לא", "מיבעיא", "בעדים", "דודאי", "צריכה", "שבועה"]) ∧
    (oath true w ≠ oath false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 91).take 1 = ["תיקו"] ∧
     (words.drop 103).take 8 = ["פוגמת", "מודיא", "במקצת", "הא", "לא", "קא", "מודיא", "במקצת"]) ∧
    (100 - 20 = (80 : Nat) ∧ admitsPart false true ≠ admitsPart true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartialPaymentAndTheUnwitnessedClause
