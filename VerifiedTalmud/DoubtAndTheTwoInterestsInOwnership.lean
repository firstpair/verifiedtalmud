import VerifiedTalmud.Catalog
/-! 50b:1. In Rabbi Yose’s case begun on 50a, the first has use and the second title. Each fixed view assigns the exemption to exactly one. Test each party separately for exemption under at least one unresolved reading. Leniency then protects both without making either reading cover both at once. -/
namespace Talmud.DoubtAndTheTwoInterestsInOwnership
open Catalog

def words : List String := ["שניהם", "ישנן", "בדין", "יום", "או", "יומים", "זה", "מפני", "שהוא", "תחתיו", "וזה", "מפני", "שהוא", "כספו", "ומספקא", "ליה", "אי", "קנין", "פירות", "כקנין", "הגוף", "דמי", "אי", "לאו", "כקנין", "הגוף", "דמי", "וספק", "נפשות", "להקל"]

abbrev covered481 (useEqualsTitle first : Bool) := useEqualsTitle == first
abbrev possible481 (first : Bool) := covered481 true first || covered481 false first

theorem textualCase (u : Bool) :
    ((words.drop 6).take 8 = ["זה", "מפני", "שהוא", "תחתיו", "וזה", "מפני", "שהוא", "כספו"]) ∧
    (covered481 u true ≠ covered481 u false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (f : Bool) :
    ((words.drop 27).take 3 = ["וספק", "נפשות", "להקל"]) ∧
    (possible481 f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DoubtAndTheTwoInterestsInOwnership
