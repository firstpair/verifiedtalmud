import VerifiedTalmud.Catalog
/-! 5b:7. Yes. Peeled. -/
namespace Talmud.PeeledMnemonic
open Catalog

def words : List String := ["(סימן", "נקלף)"]

abbrev mnemonic4685 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["(סימן"]) ∧
    (mnemonic4685 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["נקלף)"]) ∧
    (mnemonic4685 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeeledMnemonic
