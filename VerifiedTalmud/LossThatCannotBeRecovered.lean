import VerifiedTalmud.Catalog
/-! 109b:1. The flag says whether the loss is recoverable. Any unrecoverable loss. -/
namespace Talmud.LossThatCannotBeRecovered
open Catalog

def words : List String := ["וספר", "מתא", "כולן", "כמותרין", "ועומדין", "דמי", "כללא", "דמילתא", "כל", "פסידא", "דלא", "הדר", "כמותרין", "ועומדין", "דמי"]

abbrev forewarned2992 (recoverable : Bool) : Bool := !recoverable

theorem textualCase  :
    ((words.drop 0).take 6 = ["וספר", "מתא", "כולן", "כמותרין", "ועומדין", "דמי"]) ∧
    (forewarned2992 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["כל", "פסידא", "דלא", "הדר", "כמותרין", "ועומדין", "דמי"]) ∧
    (forewarned2992 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LossThatCannotBeRecovered
