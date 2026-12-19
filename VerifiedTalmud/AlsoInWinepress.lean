import VerifiedTalmud.Catalog
/-! 20b:1. Yes. Winepress. -/
namespace Talmud.AlsoInWinepress
open Catalog

def words : List String := ["וכן", "בגת"]

abbrev same5277 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וכן"]) ∧
    (same5277 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בגת"]) ∧
    (same5277 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlsoInWinepress
