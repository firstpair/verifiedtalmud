import VerifiedTalmud.Catalog
/-! 17a:1. Comes. It is prepared. -/
namespace Talmud.CalamityPrepared
open Catalog

def words : List String := ["פורענות", "מזדמנת", "לו"]

abbrev comes3695 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["פורענות"]) ∧
    (comes3695 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מזדמנת", "לו"]) ∧
    (comes3695 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalamityPrepared
