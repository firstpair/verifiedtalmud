import VerifiedTalmud.Catalog
/-! 42b:1. The flag says whether he said “in life and death”. He said so explicitly. -/
namespace Talmud.DuringLifeAndAfterDeath
open Catalog

def words : List String := ["אם", "מת", "לא", "יירשנו", "שאני", "הכא", "דקא", "א\"ל", "בחייו", "ובמותו"]

abbrev persists3226 (explicit : Bool) : Bool := explicit

theorem textualCase  :
    ((words.drop 0).take 4 = ["אם", "מת", "לא", "יירשנו"]) ∧
    (persists3226 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["שאני", "הכא", "דקא", "א\"ל", "בחייו", "ובמותו"]) ∧
    (persists3226 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DuringLifeAndAfterDeath
