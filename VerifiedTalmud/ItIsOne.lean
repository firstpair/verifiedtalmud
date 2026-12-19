import VerifiedTalmud.Catalog
/-! 36a:1. Yes. One. -/
namespace Talmud.ItIsOne
open Catalog

def words : List String := ["אחת", "היא"]

abbrev one4329 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["אחת"]) ∧
    (one4329 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["היא"]) ∧
    (one4329 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItIsOne
