import VerifiedTalmud.Catalog
/-! 81b:7–8. Compare only the exclusion of substitutes for otherwise eligible firstborn offerings. Preserve the alternative sources while testing their common application. -/
namespace Talmud.PluralAndSingularExclusionsForFirstborns
open Catalog

def paragraph7 : List String := ["אלא", "מקודש", "הם", "מאי", "טעמא", "לא", "ילפי", "קסברי", "קודש", "הם", "הם", "קריבין", "ואין", "תמורתן", "קריבה"]
def paragraph8 : List String := ["ואידך", "נפקא", "ליה", "(ויקרא", "כז,", "כו)", "מאם", "שור", "אם", "שה", "לה'", "הוא", "הוא", "קרב", "ואין", "תמורתו", "קריבה"]

def words : List String := paragraph7 ++ paragraph8
abbrev pluralRule (substitute : Bool) := !substitute
abbrev singularRule (substitute : Bool) := if substitute then false else true

theorem textualCase (s : Bool) :
    ((words.drop 10).take 5 = ["הם", "קריבין", "ואין", "תמורתן", "קריבה"] ∧
     (words.drop 27).take 5 = ["הוא", "קרב", "ואין", "תמורתו", "קריבה"]) ∧
    (pluralRule s = singularRule s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 8).take 7 = ["קודש", "הם", "הם", "קריבין", "ואין", "תמורתן", "קריבה"] ∧
     (words.drop 26).take 6 = ["הוא", "הוא", "קרב", "ואין", "תמורתו", "קריבה"]) ∧
    (pluralRule s = false ∧ singularRule s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PluralAndSingularExclusionsForFirstborns
