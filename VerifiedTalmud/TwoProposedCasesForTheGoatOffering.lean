import VerifiedTalmud.Catalog
/-! 8a:1–4. For the hypothetical inclusion of forbidden relations distinguish lack of warning for a deliberate act from lack of awareness of an inadvertent act. The reply tests candidate cases only. The further alternative concerns inadvertent cases outside exile. It adds a case beyond the common answer only when awareness would otherwise exclude it. -/
namespace Talmud.TwoProposedCasesForTheGoatOffering
open Catalog

def paragraph1 : List String := ["גילוי", "עריות", "נמי", "היכי", "דמי", "אי", "במזיד", "בר", "קטלא", "הוא", "אי", "בשוגג", "בר", "קרבן", "הוא"]
def paragraph2 : List String := ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתידע", "ליה"]
def paragraph3 : List String := ["שפיכות", "דמים", "נמי", "ה\"ד", "במזיד", "בר", "קטלא", "הוא", "אי", "בשוגג", "בר", "גלות", "הוא"]
def paragraph4 : List String := ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתידע", "ליה", "אי", "נמי", "בהנך", "דלאו", "בני", "גלות", "נינהו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev candidate1419 (intent warned aware : Bool) := if intent then !warned else !aware
abbrev blood1419 (intent warned aware exile : Bool) := candidate1419 intent warned aware || (!intent && !exile)

theorem textualCase (i w a : Bool) :
    ((words.drop 5).take 10 = ["אי", "במזיד", "בר", "קטלא", "הוא", "אי", "בשוגג", "בר", "קרבן", "הוא"] ∧
     (words.drop 15).take 8 = ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתידע", "ליה"]) ∧
    (candidate1419 i w a = true ↔ (i = true ∧ w = false) ∨ (i = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> cases a <;> decide

theorem consequence (i w a e : Bool) :
    ((words.drop 31).take 5 = ["אי", "בשוגג", "בר", "גלות", "הוא"] ∧
     (words.drop 36).take 8 = ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתידע", "ליה"] ∧
     (words.drop 44).take 7 = ["אי", "נמי", "בהנך", "דלאו", "בני", "גלות", "נינהו"]) ∧
    (blood1419 i w a e ≠ candidate1419 i w a ↔ i = false ∧ a = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> cases a <;> cases e <;> decide

end Talmud.TwoProposedCasesForTheGoatOffering
