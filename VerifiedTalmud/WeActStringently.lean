import VerifiedTalmud.Catalog
/-! 51b:1. Act. Stringently. -/
namespace Talmud.WeActStringently
open Catalog

def words : List String := ["אנן", "נעבד", "לחומרא"]

abbrev stringent3741 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אנן"]) ∧
    (stringent3741 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["נעבד", "לחומרא"]) ∧
    (stringent3741 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeActStringently
