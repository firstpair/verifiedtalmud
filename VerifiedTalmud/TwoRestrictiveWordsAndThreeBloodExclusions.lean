import VerifiedTalmud.Catalog
/-! 60a:4–8. Model each restrictive word as closing its own route to generalization. The two approaches differ over whether paired verses normally teach. The three phrases address leftovers, misuse and impurity. For improper intent require another permitting rite for people or the altar. Blood itself permits and lacks such a rite. -/
namespace Talmud.TwoRestrictiveWordsAndThreeBloodExclusions
open Catalog

def paragraph4 : List String := ["משום", "דהוי", "תרומת", "הדשן", "ועגלה", "ערופה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph5 : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למ\"ד", "מלמדין", "מאי", "איכא", "למימר", "תרי", "מיעוטי", "כתיבי", "ושמו", "הערופה"]
def paragraph6 : List String := ["והני", "תלתי", "קראי", "בדם", "ל\"ל"]
def paragraph7 : List String := ["חד", "למעוטי", "מנותר", "וחד", "למעוטי", "ממעילה", "וחד", "למעוטי", "מטומאה"]
def paragraph8 : List String := ["אבל", "מפיגול", "לא", "צריך", "למעוטי", "קרא", "דתנן", "כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליו", "משום", "פיגול", "ודם", "עצמו", "מתיר", "הוא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev extends1923 (teach ash heifer : Bool) := teach && (!ash || !heifer)

theorem textualCase (a h : Bool) :
    ((words.drop 11).take 6 = ["שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"] ∧
     (words.drop 27).take 5 = ["תרי", "מיעוטי", "כתיבי", "ושמו", "הערופה"]) ∧
    (extends1923 true a h = extends1923 false a h ↔ a = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence (p a : Bool) :
    ((words.drop 37).take 9 = ["חד", "למעוטי", "מנותר", "וחד", "למעוטי", "ממעילה", "וחד", "למעוטי", "מטומאה"] ∧
     (words.drop 65).take 4 = ["ודם", "עצמו", "מתיר", "הוא"]) ∧
    ((p || a) = false ↔ p = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.TwoRestrictiveWordsAndThreeBloodExclusions
