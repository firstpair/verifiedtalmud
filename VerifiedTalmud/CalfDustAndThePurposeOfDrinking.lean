import VerifiedTalmud.Catalog
/-! 44a:1–2. A sole testing purpose defeats this use of the act as a precedent. No general disposal rule is inferred. Fix the act and vary whether the exclusive purpose in the reply is accepted. -/
namespace Talmud.CalfDustAndThePurposeOfDrinking
open Catalog

def paragraph1 : List String := ["אשר", "עשיתם", "את", "העגל", "לקחתי", "ואשרוף", "אותו", "באש", "ואכות", "אותו", "טחון", "היטב", "עד", "אשר", "דק", "לעפר", "ואשליך", "את", "עפרו", "אל", "הנחל", "היורד", "מן", "ההר"]
def paragraph2 : List String := ["אמר", "לו", "משם", "ראיה", "הרי", "הוא", "אומר", "(שמות", "לב,", "כ)", "ויזר", "על", "פני", "המים", "וישק", "את", "בני", "ישראל", "לא", "נתכוין", "אלא", "לבודקן", "כסוטות"]

def words : List String := paragraph1 ++ paragraph2
abbrev supportsDisposal (cast testOnly : Bool) := cast && !testOnly

theorem textualCase (c : Bool) :
    ((words.drop 16).take 8 = ["ואשליך", "את", "עפרו", "אל", "הנחל", "היורד", "מן", "ההר"] ∧
     (words.drop 42).take 5 = ["לא", "נתכוין", "אלא", "לבודקן", "כסוטות"]) ∧
    (supportsDisposal c true ≠ supportsDisposal c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    ((words.drop 34).take 8 = ["ויזר", "על", "פני", "המים", "וישק", "את", "בני", "ישראל"] ∧
     (words.drop 42).take 5 = ["לא", "נתכוין", "אלא", "לבודקן", "כסוטות"]) ∧
    (supportsDisposal true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CalfDustAndThePurposeOfDrinking
