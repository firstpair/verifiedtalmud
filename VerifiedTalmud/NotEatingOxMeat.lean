import VerifiedTalmud.Catalog
/-! 72a:1. No. Ox meat. -/
namespace Talmud.NotEatingOxMeat
open Catalog

def words : List String := ["דלא", "אכלי", "בשרא", "דתורא"]

abbrev eat4496 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["דלא", "אכלי"]) ∧
    (eat4496 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["בשרא", "דתורא"]) ∧
    (eat4496 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotEatingOxMeat
