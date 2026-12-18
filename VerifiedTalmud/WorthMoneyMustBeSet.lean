import VerifiedTalmud.Catalog
/-! 8a:1. The flag says whether its value is set. Yes. -/
namespace Talmud.WorthMoneyMustBeSet
open Catalog

def words : List String := ["אף", "שוה", "כסף", "נמי", "דקייץ"]

abbrev betroths3180 (setValue : Bool) : Bool := setValue

theorem textualCase  :
    ((words.drop 0).take 3 = ["אף", "שוה", "כסף"]) ∧
    (betroths3180 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["נמי", "דקייץ"]) ∧
    (betroths3180 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorthMoneyMustBeSet
