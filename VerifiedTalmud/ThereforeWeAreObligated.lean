import VerifiedTalmud.Catalog
/-! 116b:13. The flag says whether we were redeemed. We are obligated. -/
namespace Talmud.ThereforeWeAreObligated
open Catalog

def words : List String := ["לפיכך", "אנחנו", "חייבין:"]

abbrev thank2771 (redeemed : Bool) : Bool := redeemed

theorem textualCase  :
    ((words.drop 0).take 1 = ["לפיכך"]) ∧
    (thank2771 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["אנחנו", "חייבין:"]) ∧
    (thank2771 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThereforeWeAreObligated
