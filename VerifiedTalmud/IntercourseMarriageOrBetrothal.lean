import VerifiedTalmud.Catalog
/-! 10a:6–7. Asked. The flag says whether marriage; inherits. -/
namespace Talmud.IntercourseMarriageOrBetrothal
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "ביאה", "נשואין", "עושה", "או", "אירוסין", "עושה", "נפקא", "מינה", "ליורשה"]
def paragraph7 : List String := ["וליטמא", "לה", "ולהפר", "נדריה", "אי", "אמרת", "נשואין", "עושה", "יורשה", "ומיטמא", "לה", "ומיפר", "נדריה", "ואי", "אמרת", "אירוסין", "עושה", "אינו", "יורשה", "ואינו", "מיטמא", "לה", "ואינו", "מיפר", "נדריה", "מאי"]

def words : List String := paragraph6 ++ paragraph7
abbrev inherits4113 (marriage : Bool) : Bool := marriage

theorem textualCase  :
    ((words.drop 2).take 6 = ["ביאה", "נשואין", "עושה", "או", "אירוסין", "עושה"]) ∧
    (inherits4113 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["אי", "אמרת", "נשואין", "עושה", "יורשה"]) ∧
    (inherits4113 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntercourseMarriageOrBetrothal
