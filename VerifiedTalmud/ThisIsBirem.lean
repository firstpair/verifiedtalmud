import VerifiedTalmud.Catalog
/-! 23b:1. This is Biram. Biram. -/
namespace Talmud.ThisIsBirem
open Catalog

def words : List String := ["זו", "בירם"]

abbrev place3534 : String := "Biram"

theorem textualCase  :
    ((words.drop 0).take 1 = ["זו"]) ∧
    (place3534 = "Biram") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בירם"]) ∧
    (place3534 = "Biram") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisIsBirem
