import VerifiedTalmud.Catalog
/-! 139a:1. Halakha and mishna. One place. -/
namespace Talmud.ClearHalakhaInOnePlace
open Catalog

def words : List String := ["הלכה", "ברורה", "ומשנה", "ברורה", "במקום", "אחד:"]

abbrev one4652 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הלכה", "ברורה", "ומשנה", "ברורה"]) ∧
    (one4652 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["במקום", "אחד:"]) ∧
    (one4652 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClearHalakhaInOnePlace
