import VerifiedTalmud.Catalog
/-! 81a:1. The preceding page considers the two escorts. The answer identifies knowledge of the warning needed to preserve the examination’s effectiveness. Model knowledge and reliability independently. Two reliable candidates may still differ in the specific knowledge required. -/
namespace Talmud.WhyTheEscortsNeedLearning
open Catalog

def words : List String := ["לאתרויי", "ביה"]

abbrev reason682 (knowledge trustworthy : Bool) := (knowledge,trustworthy)

theorem textualCase (k t : Bool) :
    ((words.drop 0).take 2 = ["לאתרויי", "ביה"]) ∧
    ((reason682 k t).1 = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases t <;> decide

theorem consequence  :
    ((words.drop 0).take 2 = ["לאתרויי", "ביה"]) ∧
    ((reason682 true true).2 = (reason682 false true).2 ∧ (reason682 true true).1 ≠ (reason682 false true).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheEscortsNeedLearning
