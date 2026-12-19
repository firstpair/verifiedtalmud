import VerifiedTalmud.Catalog
/-! 21b:5. First of three clusters. Third cluster completes the sequence. -/
namespace Talmud.LostProofMnemonic
open Catalog

def words : List String := ["(סימן", "פמג\"ש", "ממקגט\"י", "ככסע\"ז)"]

abbrev mnemonicGroups4431 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["(סימן", "פמג\"ש"]) ∧
    (mnemonicGroups4431 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["ככסע\"ז)"]) ∧
    (mnemonicGroups4431 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostProofMnemonic
