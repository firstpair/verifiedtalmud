import VerifiedTalmud.Catalog
/-! 66a:1. Twin sisters. Two. -/
namespace Talmud.TwinSisters
open Catalog

def words : List String := ["אחוותא"]

abbrev twins3166 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["אחוותא"]) ∧
    (twins3166 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["אחוותא"]) ∧
    (twins3166 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwinSisters
