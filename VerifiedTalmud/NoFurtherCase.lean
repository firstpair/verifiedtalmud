import VerifiedTalmud.Catalog
/-! 39a:11. No. Nothing. -/
namespace Talmud.NoFurtherCase
open Catalog

def words : List String := ["ותו", "לא", "מידי:"]

abbrev more4239 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ותו"]) ∧
    (more4239 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["לא", "מידי:"]) ∧
    (more4239 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFurtherCase
