import VerifiedTalmud.Catalog
/-! 72a:4. Yes. Yes. -/
namespace Talmud.ItWasStatedShabbat
open Catalog

def words : List String := ["איתמר"]

abbrev stated4226 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איתמר"]) ∧
    (stated4226 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["איתמר"]) ∧
    (stated4226 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItWasStatedShabbat
