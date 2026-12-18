import VerifiedTalmud.Catalog
/-! 44b:3. The flag says whether she was born Jewish. Birth in sanctity is required. -/
namespace Talmud.InIsraelExcludesGentileBirth
open Catalog

def words : List String := ["ואימא", "לרבות", "הורתה", "ולידתה", "שלא", "בקדושה", "א\"כ", "בישראל", "מאי", "אהני", "ליה"]

abbrev stoned2917 (bornJewish : Bool) : Bool := bornJewish

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואימא", "לרבות", "הורתה", "ולידתה", "שלא", "בקדושה"]) ∧
    (stoned2917 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["א\"כ", "בישראל", "מאי", "אהני", "ליה"]) ∧
    (stoned2917 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InIsraelExcludesGentileBirth
