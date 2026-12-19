import VerifiedTalmud.Catalog
/-! 91b:1. Licentiousness. Licentiousness. -/
namespace Talmud.Licentiousness
open Catalog

def words : List String := ["פריצותא"]

abbrev concern5372 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["פריצותא"]) ∧
    (concern5372 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["פריצותא"]) ∧
    (concern5372 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.Licentiousness
