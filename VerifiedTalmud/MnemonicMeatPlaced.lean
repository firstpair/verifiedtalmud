import VerifiedTalmud.Catalog
/-! 113a:9. Yes. Meat placed, outcome. -/
namespace Talmud.MnemonicMeatPlaced
open Catalog

def words : List String := ["(סימן", "בישרא", "דמנח", "נפקותא)"]

abbrev mnemonic3824 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["(סימן"]) ∧
    (mnemonic3824 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["בישרא", "דמנח", "נפקותא)"]) ∧
    (mnemonic3824 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicMeatPlaced
