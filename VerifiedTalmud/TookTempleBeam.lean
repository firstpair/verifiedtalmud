import VerifiedTalmud.Catalog
/-! 19b:12. Beam. No. -/
namespace Talmud.TookTempleBeam
open Catalog

def words : List String := ["מתני׳", "נטל", "אבן", "או", "קורה", "של", "הקדש", "הרי", "זה", "לא", "מעל"]

abbrev misused5676 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 6 = ["נטל", "אבן", "או", "קורה", "של", "הקדש"]) ∧
    (misused5676 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["הרי", "זה", "לא", "מעל"]) ∧
    (misused5676 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TookTempleBeam
