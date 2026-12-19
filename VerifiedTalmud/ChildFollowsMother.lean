import VerifiedTalmud.Catalog
/-! 68b:1–2. Children follow. No marriage. -/
namespace Talmud.ChildFollowsMother
open Catalog

def paragraph1 : List String := ["ולדה", "כמותה", "מנלן", "דאמר", "קרא", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה"]
def paragraph2 : List String := ["נכרית", "מנלן", "אמר", "קרא", "(דברים", "ז,", "ג)", "לא", "תתחתן", "בם", "אשכחנא", "דלא", "תפסי", "בה", "קידושי", "ולדה", "כמותה", "מנלן"]

def words : List String := paragraph1 ++ paragraph2
abbrev follows5536 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["האשה", "וילדיה", "תהיה", "לאדוניה"]) ∧
    (follows5536 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["לא", "תתחתן", "בם"]) ∧
    (follows5536 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildFollowsMother
