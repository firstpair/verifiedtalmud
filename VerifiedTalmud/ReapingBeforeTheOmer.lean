import VerifiedTalmud.Catalog
/-! 71a:8. The flag says whether there is such a need. Not sheaves, but bunches. -/
namespace Talmud.ReapingBeforeTheOmer
open Catalog

def words : List String := ["וקוצרין", "מפני", "נטיעות", "מפני", "בית", "האבל", "מפני", "ביטול", "בית", "המדרש", "לא", "יעשה", "אותן", "כריכות", "אבל", "מניחין", "צבתים"]

abbrev mayReap3357 (need : Bool) : Bool := need

theorem textualCase  :
    ((words.drop 0).take 6 = ["וקוצרין", "מפני", "נטיעות", "מפני", "בית", "האבל"]) ∧
    (mayReap3357 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["לא", "יעשה", "אותן", "כריכות", "אבל", "מניחין", "צבתים"]) ∧
    (mayReap3357 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReapingBeforeTheOmer
