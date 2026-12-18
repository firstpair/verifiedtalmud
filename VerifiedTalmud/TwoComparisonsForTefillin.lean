import VerifiedTalmud.Catalog
/-! 34a:6–8. Count juxtaposition in each of the two paragraphs once. Under the preference for a repeated juxtaposition the study rule controls the tefillin step regardless of the proposed mezuza comparison. The appeal to long life supports including women in mezuza while the study comparison supports the tefillin exemption. A true flag denotes exemption. This models the argument without extending it to every time-bound commandment. -/
namespace Talmud.TwoComparisonsForTefillin
open Catalog

def paragraph6 : List String := ["ומצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות:", "מנלן", "גמר", "מתפילין", "מה", "תפילין", "נשים", "פטורות", "אף", "כל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות", "ותפילין", "גמר", "לה", "מתלמוד", "תורה", "מה", "תלמוד", "תורה", "נשים", "פטורות", "אף", "תפילין", "נשים", "פטורות"]
def paragraph7 : List String := ["ונקיש", "תפילין", "למזוזה", "תפילין", "לתלמוד", "תורה", "איתקיש", "בין", "בפרשה", "ראשונה", "בין", "בפרשה", "שניה", "תפילין", "למזוזה", "בפרשה", "שניה", "לא", "איתקיש"]
def paragraph8 : List String := ["ונקיש", "מזוזה", "לתלמוד", "תורה", "לא", "סלקא", "דעתך", "דכתיב", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "גברי", "בעי", "חיי", "נשי", "לא", "בעי", "חיי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev links1429 (first second : Bool) := first.toNat + second.toNat
abbrev transfer1429 (studyExempt mezuzaExempt : Bool) := if links1429 true true > links1429 true false then studyExempt else mezuzaExempt

theorem textualCase (s m : Bool) :
    ((words.drop 7).take 2 = ["גמר", "מתפילין"] ∧
     (words.drop 21).take 5 = ["ותפילין", "גמר", "לה", "מתלמוד", "תורה"] ∧
     (words.drop 38).take 10 = ["תפילין", "לתלמוד", "תורה", "איתקיש", "בין", "בפרשה", "ראשונה", "בין", "בפרשה", "שניה"]) ∧
    (links1429 true true = 2 ∧ links1429 true false = 1 ∧ transfer1429 s m = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence  :
    ((words.drop 48).take 6 = ["תפילין", "למזוזה", "בפרשה", "שניה", "לא", "איתקיש"] ∧
     (words.drop 65).take 10 = ["למען", "ירבו", "ימיכם", "גברי", "בעי", "חיי", "נשי", "לא", "בעי", "חיי"]) ∧
    (transfer1429 true false = true ∧ transfer1429 true false ≠ false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoComparisonsForTefillin
