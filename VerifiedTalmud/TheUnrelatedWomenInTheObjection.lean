import VerifiedTalmud.Catalog
/-! 143a:8. The sisters cannot both be betrothed. The inference leaves the unrelated women betrothed. The objection tests a collective failure rule when an ineligible party is included. It conflicts with the inference precisely for unrelated women. -/
namespace Talmud.TheUnrelatedWomenInTheObjection
open Catalog

def words : List String := ["אחיות", "הוא", "דאין", "מקודשות", "הא", "נכריות", "מקודשות", "ואמאי", "את", "וחמור", "היא"]

abbrev separate383 (sister : Bool) := !sister
abbrev joint383 (sister : Bool) := separate383 sister && separate383 true

theorem textualCase  :
    ((words.drop 0).take 7 = ["אחיות", "הוא", "דאין", "מקודשות", "הא", "נכריות", "מקודשות"]) ∧
    (separate383 true = false ∧ separate383 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 7).take 4 = ["ואמאי", "את", "וחמור", "היא"]) ∧
    (joint383 s ≠ separate383 s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheUnrelatedWomenInTheObjection
