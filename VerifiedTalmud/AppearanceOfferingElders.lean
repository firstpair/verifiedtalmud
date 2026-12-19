import VerifiedTalmud.Catalog
/-! 93a:17. View. Asked. -/
namespace Talmud.AppearanceOfferingElders
open Catalog

def words : List String := ["ולמאן", "דאמר", "מעולת", "ראייה", "מאי", "טעמא", "לא", "יליף", "מן", "זקני", "עדה"]

abbrev derived4944 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולמאן", "דאמר", "מעולת", "ראייה"]) ∧
    (derived4944 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["מאי", "טעמא", "לא", "יליף", "מן", "זקני", "עדה"]) ∧
    (derived4944 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppearanceOfferingElders
