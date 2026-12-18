import VerifiedTalmud.Catalog
/-! 77b:2. Four words. Shield, herbs, wall. -/
namespace Talmud.LadderShieldHerbs
open Catalog

def words : List String := ["(סימן", "סול\"ם", "תרי\"ס", "סמני\"ן", "בכות\"ל)"]

abbrev mnemonic3107 : List String := ["ladder","shield","herbs","wall"]

theorem textualCase  :
    ((words.drop 0).take 2 = ["(סימן", "סול\"ם"]) ∧
    (mnemonic3107.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["תרי\"ס", "סמני\"ן", "בכות\"ל)"]) ∧
    (mnemonic3107.tail = ["shield","herbs","wall"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LadderShieldHerbs
