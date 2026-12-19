import VerifiedTalmud.Catalog
/-! 22a:4. Yes. Shin-nun-bet-alef. -/
namespace Talmud.MnemonicShinNunBetAlef
open Catalog

def words : List String := ["סימן", "שנבא\"י", "שנ\"ז:"]

abbrev mnemonic3716 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["סימן"]) ∧
    (mnemonic3716 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["שנבא\"י", "שנ\"ז:"]) ∧
    (mnemonic3716 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicShinNunBetAlef
