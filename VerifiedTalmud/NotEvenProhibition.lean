import VerifiedTalmud.Catalog
/-! 36b:1. Yes. Not even that. -/
namespace Talmud.NotEvenProhibition
open Catalog

def words : List String := ["אלא", "איפוך", "אפילו", "באיסורא", "לית", "ליה"]

abbrev prohibition3865 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלא", "איפוך"]) ∧
    (prohibition3865 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["אפילו", "באיסורא", "לית", "ליה"]) ∧
    (prohibition3865 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotEvenProhibition
