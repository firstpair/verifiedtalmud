import VerifiedTalmud.Catalog
/-! 58a:1. None. Bride crowns. -/
namespace Talmud.NoBrideCrownConcern
open Catalog

def words : List String := ["אין", "בה", "משום", "עטרות", "כלות"]

abbrev concern5585 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["אין", "בה"]) ∧
    (concern5585 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["משום", "עטרות", "כלות"]) ∧
    (concern5585 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoBrideCrownConcern
