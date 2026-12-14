import VerifiedTalmud.Catalog
/-! 71a:12–13. Use ordered instants for the first morning, the following evening and the second morning. Compare only the two proposed deadlines. Assume the portions cannot remain valid later than the evening limit for the meat. The conclusion is conditional on that premise. -/
namespace Talmud.FirstMorningObjection
open Catalog

def paragraph12 : List String := ["אמר", "רב", "כהנא", "מנין", "לאימורי", "חגיגת", "חמשה", "עשר", "שנפסלין", "בלינה", "שנאמר", "(שמות", "כג,", "יח)", "ולא", "ילין", "חלב", "חגי", "עד", "בקר", "וסמיך", "ליה", "ראשית", "למימרא", "דהאי", "בקר", "בקר", "ראשון"]
def paragraph13 : List String := ["מתקיף", "לה", "רב", "יוסף", "טעמא", "דכתב", "ראשית", "הא", "לא", "כתב", "ראשית", "הוה", "אמינא", "מאי", "בקר", "בקר", "שני", "מי", "איכא", "מידי", "דבשר", "איפסיל", "ליה", "מאורתא", "ואמורין", "עד", "צפרא"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 1 = ["יוסף"]) else
  false

theorem textualCase (a e b d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 2 = ["בקר", "ראשון"] ∧
     (words.drop 43).take 2 = ["בקר", "שני"]) ∧
    (a < e → e < b → (d = a ∨ d = b) → (d < e ↔ d = a)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a e b d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 4 = ["מתקיף", "לה", "רב", "יוסף"] ∧
     (words.drop 48).take 7 = ["דבשר", "איפסיל", "ליה", "מאורתא", "ואמורין", "עד", "צפרא"]) ∧
    (a < e → e < b → (d = a ∨ d = b) → d ≤ e → d = a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstMorningObjection
