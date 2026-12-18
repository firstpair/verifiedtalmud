import VerifiedTalmud.Catalog
/-! 15b:1–4. The flag says whether he is liable to death. No ransom is taken for a murderer. -/
namespace Talmud.OwnerByTheSword
open Catalog

def paragraph1 : List String := ["אימא", "לקטלא", "הוא", "דאתא", "א\"כ", "ליכתוב", "וגם", "בעליו", "ולישתוק"]
def paragraph2 : List String := ["אי", "כתב", "רחמנא", "הכי", "הוה", "אמינא", "בסקילה", "בסקילה", "ס\"ד", "קטל", "איהו", "בסייף", "ממונו", "בסקילה"]
def paragraph3 : List String := ["ודילמא", "האי", "דכתב", "רחמנא", "יומת", "לאקולי", "עילויה", "לאפוקי", "מסייף", "לחנק", "הניחא", "למאן", "דאמר", "חנק", "חמור", "אלא", "למאן", "דאמר", "חנק", "קיל", "מאי", "איכא", "למימר"]
def paragraph4 : List String := ["לא", "ס\"ד", "דכתיב", "(שמות", "כא,", "ל)", "אם", "כופר", "יושת", "עליו", "ואי", "ס\"ד", "בר", "קטלא", "הוא", "והכתיב", "(במדבר", "לה,", "לא)", "לא", "תקחו", "כופר", "לנפש", "רוצח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev ransom2285 (executed : Bool) := !executed

theorem textualCase  :
    ((words.drop 52).take 4 = ["אם", "כופר", "יושת", "עליו"]) ∧
    (ransom2285 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 65).take 5 = ["לא", "תקחו", "כופר", "לנפש", "רוצח"]) ∧
    (ransom2285 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnerByTheSword
