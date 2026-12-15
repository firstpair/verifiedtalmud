import VerifiedTalmud.Catalog
/-! 13b:6. Assume the proposed mixture contains representative shares of each harvest. True denotes new produce. Apply the same-year constraint independently of how the pile is mixed. -/
namespace Talmud.AbayeMixedHarvestShares
open Catalog

def words : List String := ["א\"ל", "אביי", "ויצבור", "גורנו", "לתוכו", "ונמצא", "תורם", "מן", "החדש", "שבו", "על", "החדש", "שבו", "מן", "הישן", "שבו", "על", "הישן", "שבו"]

abbrev coversYear (fromNew forNew : Bool) := fromNew == forNew

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 11 = ["ויצבור", "גורנו", "לתוכו", "ונמצא", "תורם", "מן", "החדש", "שבו", "על", "החדש", "שבו"]) ∧
    (coversYear y y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 6 = ["מן", "הישן", "שבו", "על", "הישן", "שבו"]) ∧
    (coversYear y (!y) = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.AbayeMixedHarvestShares
