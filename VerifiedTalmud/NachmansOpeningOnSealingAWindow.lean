import VerifiedTalmud.Catalog
/-! 59b:11. The page supplies the attribution. The operative case starts on 60a. Read with 60a.1, where the window is sealed in the owner’s presence. The inference rests on witnessing the loss of light without objecting. This models that route alone. -/
namespace Talmud.NachmansOpeningOnSealingAWindow
open Catalog

def words : List String := ["אמר", "רב", "נחמן"]

abbrev immediate123 (present protest : Bool) := present && !protest

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) ∧
    (words = ["אמר","רב","נחמן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 2 = ["רב", "נחמן"]) ∧
    (immediate123 p r = true ↔ p = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.NachmansOpeningOnSealingAWindow
