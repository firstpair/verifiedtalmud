import VerifiedTalmud.Catalog
/-! 39b:1. Yes. Seventh-year sanctity. -/
namespace Talmud.EatInSeventhSanctity
open Catalog

def words : List String := ["ובא", "ואוכלן", "בקדושת", "שביעית"]

abbrev sanctity5382 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ובא"]) ∧
    (sanctity5382 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["ואוכלן", "בקדושת", "שביעית"]) ∧
    (sanctity5382 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EatInSeventhSanctity
