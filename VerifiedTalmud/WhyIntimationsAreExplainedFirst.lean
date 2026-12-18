import VerifiedTalmud.Catalog
/-! 2b:1–3. Compare the principal-case precedent from inheritance with the special preference for derived intimations here. True means giving intimations first place. Apply the preference only in explanation. Keep the scriptural basis first in the opening. In this proposed account the preference for derived material accounts exactly for the switch. -/
namespace Talmud.WhyIntimationsAreExplainedFirst
open Catalog

def paragraph1 : List String := ["גבי", "יש", "נוחלין", "נמי", "מפרש", "עיקר", "נחלה", "ברישא"]
def paragraph2 : List String := ["אלא", "[הכא]", "לפרוש", "כינויי", "ברישא", "אלא", "היינו", "טעם", "ידות", "הואיל", "ואתיין", "ליה", "מדרשא", "חביבין", "ליה"]
def paragraph3 : List String := ["וליפתח", "בהון", "ברישא", "תנא", "כי", "מתחיל", "מתחיל", "בעיקר", "קרבן", "ולענין", "פירושי", "מפרש", "ידות", "ברישא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev first1452 (explanation derivedFavored : Bool) := explanation && derivedFavored

theorem textualCase (f : Bool) :
    ((words.drop 0).take 8 = ["גבי", "יש", "נוחלין", "נמי", "מפרש", "עיקר", "נחלה", "ברישא"] ∧
     (words.drop 16).take 7 = ["ידות", "הואיל", "ואתיין", "ליה", "מדרשא", "חביבין", "ליה"]) ∧
    (first1452 false f = false ∧ first1452 true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 23).take 3 = ["וליפתח", "בהון", "ברישא"] ∧
     (words.drop 26).take 11 = ["תנא", "כי", "מתחיל", "מתחיל", "בעיקר", "קרבן", "ולענין", "פירושי", "מפרש", "ידות", "ברישא:"]) ∧
    (first1452 false f ≠ first1452 true f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhyIntimationsAreExplainedFirst
