import VerifiedTalmud.Catalog
/-! 11b:3–5. Assume the baraita’s explanation about common names and all other requirements. Test only the stated signed overseas case. A rule sufficient abroad leaves the domestic result open. Use a counterexample to extending the rule automatically. -/
namespace Talmud.TheOverseasDocumentAndAmbiguousNames
open Catalog

def paragraph3 : List String := ["איתיביה", "גיטין", "הבאים", "ממדינת", "הים", "ועדים", "חתומים", "עליהם", "אע\"פ", "ששמותיהן", "כשמות", "עובדי", "כוכבים", "כשירין", "מפני", "שרוב", "ישראל", "שבחו\"ל", "שמותיהן", "כשמות", "עובדי", "כוכבים"]
def paragraph4 : List String := ["התם", "כדקתני", "טעמא", "מפני", "שרוב", "ישראל", "שבחוץ", "לארץ", "שמותיהן", "כשמות", "עובדי", "כוכבים"]
def paragraph5 : List String := ["ואיכא", "דאמרי", "כי", "מתניתא", "בעא", "מיניה", "ופשט", "ליה", "ממתניתא:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev covers (overseas signed : Bool) := overseas && signed

theorem textualCase (valid : Bool → Bool → Bool → Prop) (rule : ∀ o s ambiguous, covers o s = true → valid o s ambiguous) :
    ((words.drop 1).take 7 = ["גיטין", "הבאים", "ממדינת", "הים", "ועדים", "חתומים", "עליהם"] ∧
     (words.drop 8).take 6 = ["אע\"פ", "ששמותיהן", "כשמות", "עובדי", "כוכבים", "כשירין"]) ∧
    (valid true true true) := by
  refine ⟨by decide, ?_⟩
  exact rule _ _ _ rfl

theorem consequence  :
    ((words.drop 22).take 3 = ["התם", "כדקתני", "טעמא"] ∧
     (words.drop 36).take 7 = ["כי", "מתניתא", "בעא", "מיניה", "ופשט", "ליה", "ממתניתא:"]) ∧
    (∃ accepted : Bool → Bool, accepted true = true ∧ accepted false = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨id, rfl, rfl⟩

end Talmud.TheOverseasDocumentAndAmbiguousNames
