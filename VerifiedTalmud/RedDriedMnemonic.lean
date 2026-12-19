import VerifiedTalmud.Catalog
/-! 46b:4. Red. Dried scabs. -/
namespace Talmud.RedDriedMnemonic
open Catalog

def words : List String := ["(אהיני", "סומקא", "דיבש", "גילדי", "סימן)"]

abbrev mnemonic5149 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["(אהיני", "סומקא"]) ∧
    (mnemonic5149 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["דיבש", "גילדי", "סימן)"]) ∧
    (mnemonic5149 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedDriedMnemonic
