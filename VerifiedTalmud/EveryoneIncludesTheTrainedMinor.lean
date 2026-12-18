import VerifiedTalmud.Catalog
/-! 2b:17–18. The flag says whether the minor reached the age of training. The same addition is asked; an untrained minor is not included. -/
namespace Talmud.EveryoneIncludesTheTrainedMinor
open Catalog

def paragraph17 : List String := ["הכל", "חייבין", "בתקיעת", "שופר", "לאיתויי", "מאי", "לאיתויי", "קטן", "שהגיע", "לחינוך", "דתנן", "אין", "מעכבין", "את", "הקטן", "מלתקוע", "ביו\"ט"]
def paragraph18 : List String := ["הכל", "חייבין", "במקרא", "מגילה", "הכל", "כשרין", "לקרות", "את", "המגילה", "לאיתויי"]

def words : List String := paragraph17 ++ paragraph18
abbrev included2433 (trained : Bool) : Bool := trained

theorem textualCase  :
    ((words.drop 6).take 4 = ["לאיתויי", "קטן", "שהגיע", "לחינוך"]) ∧
    (included2433 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 10 = ["הכל", "חייבין", "במקרא", "מגילה", "הכל", "כשרין", "לקרות", "את", "המגילה", "לאיתויי"]) ∧
    (included2433 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveryoneIncludesTheTrainedMinor
