import VerifiedTalmud.Catalog
/-! 48a:6. First record cancellation of the associates’ declaration and then the decree on doubtful produce of the other group. Compare the assignments of the ordinances without inferring that every producer in a group behaves identically. -/
namespace Talmud.TwoDistinctTitheEnactments
open Catalog

def words : List String := ["תרתי", "תקן", "ביטל", "וידוי", "דחבירים", "וגזר", "על", "דמאי", "של", "עמי", "הארץ"]

abbrev measures (associate : Bool) := (associate, !associate)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 11 = ["תרתי", "תקן", "ביטל", "וידוי", "דחבירים", "וגזר", "על", "דמאי", "של", "עמי", "הארץ"]) ∧
    ((measures a).1 ≠ (measures a).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 2).take 9 = ["ביטל", "וידוי", "דחבירים", "וגזר", "על", "דמאי", "של", "עמי", "הארץ"]) ∧
    (measures (!a) = (measures a).swap) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoDistinctTitheEnactments
