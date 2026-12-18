import VerifiedTalmud.Catalog
/-! 71b:15. Twelve. From “you shall make the robe of the ephod”. -/
namespace Talmud.RobeOfTwelveStrands
open Catalog

def words : List String := ["מעיל", "שנים", "עשר", "מנא", "לן", "דכתיב", "(שמות", "כח,", "לא)", "ועשית", "את", "מעיל", "האפוד"]

abbrev strands2706 : Nat := 12

theorem textualCase  :
    ((words.drop 0).take 5 = ["מעיל", "שנים", "עשר", "מנא", "לן"]) ∧
    (strands2706 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["ועשית", "את", "מעיל", "האפוד"]) ∧
    (strands2706 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RobeOfTwelveStrands
