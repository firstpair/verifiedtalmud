import VerifiedTalmud.Catalog
/-! 28b:16. Rav Yosef; the flag says whether in a gentile court. Only a gentile court. -/
namespace Talmud.OnlyInAGentileCourt
open Catalog

def words : List String := ["א\"ד", "א\"ר", "יוסף", "ל\"ש", "אלא", "בב\"ד", "של", "עובדי", "כוכבים"]

abbrev stringencies3424 (gentileCourt : Bool) : Bool := gentileCourt

theorem textualCase  :
    ((words.drop 0).take 3 = ["א\"ד", "א\"ר", "יוסף"]) ∧
    (stringencies3424 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["ל\"ש", "אלא", "בב\"ד", "של", "עובדי", "כוכבים"]) ∧
    (stringencies3424 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyInAGentileCourt
