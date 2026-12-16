import VerifiedTalmud.Catalog
/-! 91b:7–8. Houses may join within their courtyard although the courtyards have not joined each other. The two flags track these separate relationships. The missing arrangement is the common participation across courts. Internal participation need not be denied. -/
namespace Talmud.WhichCourtyardsDidNotJoin
open Catalog

def paragraph7 : List String := ["טעמא", "דלא", "עירבו", "הא", "עירבו", "לא", "מאי", "לא", "עירבו", "לא", "עירבו", "חצירות", "בהדי", "הדדי", "הא", "חצר", "ובתים", "עירבו"]
def paragraph8 : List String := ["והא", "לא", "עירבו", "קתני", "מאי", "לא", "עירבו", "לא", "נשתתפו"]

def words : List String := paragraph7 ++ paragraph8
abbrev arrangement128 (withinCourt acrossCourts : Bool) := withinCourt && !acrossCourts

theorem textualCase  :
    ((words.drop 9).take 9 = ["לא", "עירבו", "חצירות", "בהדי", "הדדי", "הא", "חצר", "ובתים", "עירבו"]) ∧
    (arrangement128 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i a : Bool) :
    ((words.drop 22).take 5 = ["מאי", "לא", "עירבו", "לא", "נשתתפו"]) ∧
    (arrangement128 i a = true ↔ i = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.WhichCourtyardsDidNotJoin
