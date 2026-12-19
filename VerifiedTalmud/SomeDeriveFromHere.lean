import VerifiedTalmud.Catalog
/-! 98a:1. From here. From there. -/
namespace Talmud.SomeDeriveFromHere
open Catalog

def words : List String := ["איכא", "דנפקא", "ליה", "מהכא", "ואיכא", "דנפקא", "ליה", "מהכא"]

abbrev sources5387 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["איכא", "דנפקא", "ליה", "מהכא"]) ∧
    (sources5387 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ואיכא", "דנפקא", "ליה", "מהכא"]) ∧
    (sources5387 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SomeDeriveFromHere
