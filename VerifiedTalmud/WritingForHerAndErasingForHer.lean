import VerifiedTalmud.Catalog
/-! 13b:1–2. The intended woman at writing controls the bill of divorce. Matching names do not supply that designation. The response identifies erasure as the relevant act for the scroll. The two intent tests diverge exactly when the designations differ. -/
namespace Talmud.WritingForHerAndErasingForHer
open Catalog

def paragraph1 : List String := ["ונמלך", "ומצאו", "בן", "עירו", "ואמר", "שמך", "כשמי", "ושם", "אשתך", "כשם", "אשתי", "פסול", "לגרש", "בו"]
def paragraph2 : List String := ["הכי", "השתא", "התם", "(דברים", "כד,", "א)", "וכתב", "לה", "כתיב", "בעינן", "כתיבה", "לשמה", "הכא", "ועשה", "לה", "כתיב", "בעינן", "עשייה", "לשמה", "עשייה", "דידה", "מחיקה", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev intent347 (get written erased : Bool) := if get then written else erased

theorem textualCase (e : Bool) :
    ((words.drop 5).take 9 = ["שמך", "כשמי", "ושם", "אשתך", "כשם", "אשתי", "פסול", "לגרש", "בו"] ∧
     (words.drop 20).take 6 = ["וכתב", "לה", "כתיב", "בעינן", "כתיבה", "לשמה"]) ∧
    (intent347 true false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w e : Bool) :
    ((words.drop 27).take 10 = ["ועשה", "לה", "כתיב", "בעינן", "עשייה", "לשמה", "עשייה", "דידה", "מחיקה", "היא"]) ∧
    (intent347 true w e ≠ intent347 false w e ↔ w ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.WritingForHerAndErasingForHer
