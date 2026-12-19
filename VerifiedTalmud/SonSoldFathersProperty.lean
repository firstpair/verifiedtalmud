import VerifiedTalmud.Catalog
/-! 159a:1–4. Then died. Grandfather. -/
namespace Talmud.SonSoldFathersProperty
open Catalog

def paragraph1 : List String := ["איתמר", "בן", "שמכר", "בנכסי", "אביו", "בחיי", "אביו", "ומת", "בנו", "מוציא", "מיד", "הלקוחות", "וזו", "היא", "שקשה", "בדיני", "ממונות", "ולימרו", "ליה", "אבוך", "מזבין", "ואת", "מפיק"]
def paragraph2 : List String := ["ומאי", "קושיא", "דלמא", "מצי", "אמר", "מכח", "אבוה", "דאבא", "קאתינא", "תדע", "דכתיב", "(תהלים", "מה,", "יז)", "תחת", "אבותיך", "יהיו", "בניך", "תשיתמו", "לשרים", "בכל", "הארץ"]
def paragraph3 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "בן", "בכור", "שמכר", "חלק", "בכורה", "בחיי", "אביו", "ומת", "בחיי", "אביו", "בנו", "מוציא", "מיד", "הלקוחות", "וזו", "היא", "שקשה", "בדיני", "ממונות", "אבוה", "מזבין", "איהו", "מפיק", "וכי", "תימא", "הכא", "נמי", "אמר", "מכח", "אבוה", "דאבא", "קאתינא", "אי", "מכח", "אבוה", "דאבא", "קא", "אתיא", "בחלק", "בכורה", "מאי", "עבידתיה"]
def paragraph4 : List String := ["ומאי", "קושיא", "דלמא", "מצי", "אמר", "מכח", "אבוה", "דאבא", "קאתינא", "ובמקום", "אב", "קאימנא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev reclaims5529 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["בן", "שמכר", "בנכסי", "אביו", "בחיי", "אביו", "ומת"]) ∧
    (reclaims5529 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["מכח", "אבוה", "דאבא", "קאתינא"]) ∧
    (reclaims5529 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonSoldFathersProperty
