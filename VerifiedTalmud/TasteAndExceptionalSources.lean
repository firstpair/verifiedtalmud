import VerifiedTalmud.Catalog
/-! 44b:11–14. Hold absorption fixed in both examples. Compare the Torah-level outcomes in the passage. The Sages invoke detrimental flavor to classify the source as exceptional. Test whether it can support this analogy. -/
namespace Talmud.TasteAndExceptionalSources
open Catalog

def paragraph11 : List String := ["אלא", "דאי", "תרו", "ליה", "כולי", "יומא", "בחלבא", "שרי", "בשיל", "ליה", "בשולי", "אסור"]
def paragraph12 : List String := ["ור\"ע", "נמי", "בשר", "בחלב", "ודאי", "חידוש", "הוא"]
def paragraph13 : List String := ["אלא", "יליף", "מגיעולי", "נכרים", "גיעולי", "נכרים", "לאו", "טעמא", "בעלמא", "הוא", "ואסור", "הכא", "נמי", "ל\"ש"]
def paragraph14 : List String := ["ורבנן", "גיעולי", "נכרים", "נמי", "חידוש", "הוא", "דהא", "כל", "נותן", "טעם", "לפגם", "מותר", "דגמרינן", "מנבילה", "והכא", "אסור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev analogy (taste exceptional : Bool) := taste && !exceptional
abbrev meatMilk (cooked : Bool) := cooked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 12).take 1 = ["ור\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 11 = ["דאי", "תרו", "ליה", "כולי", "יומא", "בחלבא", "שרי", "בשיל", "ליה", "בשולי", "אסור"] ∧
     (words.drop 12).take 7 = ["ור\"ע", "נמי", "בשר", "בחלב", "ודאי", "חידוש", "הוא"]) ∧
    (meatMilk false ≠ meatMilk true ∧ analogy true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 4 = ["אלא", "יליף", "מגיעולי", "נכרים"] ∧
     (words.drop 33).take 6 = ["ורבנן", "גיעולי", "נכרים", "נמי", "חידוש", "הוא"] ∧
     (words.drop 40).take 5 = ["כל", "נותן", "טעם", "לפגם", "מותר"]) ∧
    (analogy true e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TasteAndExceptionalSources
