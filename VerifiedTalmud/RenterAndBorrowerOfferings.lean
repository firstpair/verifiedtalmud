import VerifiedTalmud.Catalog
/-! 36a:1. Guilt offering. Reversed. -/
namespace Talmud.RenterAndBorrowerOfferings
open Catalog

def words : List String := ["פעמים", "ששניהם", "באשם", "פעמים", "שהשוכר", "בחטאת", "והשואל", "באשם", "פעמים", "שהשוכר", "באשם", "והשואל", "בחטאת"]

abbrev cases4174 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 3 = ["פעמים", "ששניהם", "באשם"]) ∧
    (cases4174 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["פעמים", "שהשוכר", "באשם", "והשואל", "בחטאת"]) ∧
    (cases4174 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenterAndBorrowerOfferings
