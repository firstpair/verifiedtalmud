import VerifiedTalmud.Catalog
/-! 87a:16. Word. Law. -/
namespace Talmud.JudgmentIsLaw
open Catalog

def words : List String := ["משפט", "זה", "הדין"]

abbrev law5175 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["משפט"]) ∧
    (law5175 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["זה", "הדין"]) ∧
    (law5175 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgmentIsLaw
