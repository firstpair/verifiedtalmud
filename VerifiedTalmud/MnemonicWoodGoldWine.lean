import VerifiedTalmud.Catalog
/-! 106b:13. Yes. Wood, gold, wine, burnt, thanks, ox. -/
namespace Talmud.MnemonicWoodGoldWine
open Catalog

def words : List String := ["(סימן", "עצי\"ם", "זה\"ב", "יי\"ן", "עול\"ה", "תוד\"ה", "שו\"ר):"]

abbrev mnemonic3872 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["(סימן"]) ∧
    (mnemonic3872 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["עצי\"ם", "זה\"ב", "יי\"ן", "עול\"ה", "תוד\"ה", "שו\"ר):"]) ∧
    (mnemonic3872 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicWoodGoldWine
