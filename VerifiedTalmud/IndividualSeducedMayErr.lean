import VerifiedTalmud.Catalog
/-! 61b:1–2. Asked. The flag says whether many; they consult. -/
namespace Talmud.IndividualSeducedMayErr
open Catalog

def paragraph1 : List String := ["מ\"ש", "איהו", "מינן", "דידן", "ואין", "דקאמרי", "אחוכי", "עליה"]
def paragraph2 : List String := ["ומתני'", "כאן", "ביחיד", "הניסת", "כאן", "ברבים", "הניסתים", "יחיד", "לא", "מימלך", "וטעי", "בתריה", "רבים", "מימלכי", "ולא", "טעו", "בתריה"]

def words : List String := paragraph1 ++ paragraph2
abbrev consults4296 (many : Bool) : Bool := many

theorem textualCase  :
    ((words.drop 0).take 5 = ["מ\"ש", "איהו", "מינן", "דידן", "ואין"]) ∧
    (consults4296 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 10 = ["יחיד", "לא", "מימלך", "וטעי", "בתריה", "רבים", "מימלכי", "ולא", "טעו", "בתריה"]) ∧
    (consults4296 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualSeducedMayErr
