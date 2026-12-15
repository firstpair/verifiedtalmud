import VerifiedTalmud.Catalog
/-! 25b:8. Count the nine cues as written. The short names alone do not resolve individual identities. Remove four cues from either end of the nine-name sequence. -/
namespace Talmud.NineCuesInTheMourningMnemonic
open Catalog

def words : List String := ["(חנין", "יוחנן", "זירא", "אבא", "יעקב", "יוסי", "שמואל", "חייא", "מנחם", "סימן)"]

abbrev mnemonic := words.take 9

theorem textualCase  :
    ((words.drop 0).take 3 = ["(חנין", "יוחנן", "זירא"] ∧
     (words.drop 8).take 2 = ["מנחם", "סימן)"]) ∧
    (mnemonic.length = 9 ∧ words.drop 9 = ["סימן)"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["זירא", "אבא", "יעקב", "יוסי", "שמואל"]) ∧
    ((mnemonic.drop 4).take 1 = ["יעקב"] ∧ (mnemonic.drop 5).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineCuesInTheMourningMnemonic
