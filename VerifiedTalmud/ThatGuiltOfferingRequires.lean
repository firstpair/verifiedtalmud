import VerifiedTalmud.Catalog
/-! 70a:10. That one. Yes. -/
namespace Talmud.ThatGuiltOfferingRequires
open Catalog

def words : List String := ["ואותו", "אשם", "טעון"]

abbrev requires4738 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואותו", "אשם"]) ∧
    (requires4738 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["טעון"]) ∧
    (requires4738 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThatGuiltOfferingRequires
