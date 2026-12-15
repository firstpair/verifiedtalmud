import VerifiedTalmud.Catalog
/-! 3a:19–20. Compare sharing a prohibition, an offering or liability to excision. The flags express possible grounds for combining the two minorities. Only the offering test changes its answer. Whether common excision suffices remains unresolved. -/
namespace Talmud.ThreeTestsForCombiningMinorities
open Catalog

def paragraph19 : List String := ["ואת\"ל", "שם", "חלב", "הוא", "ומצטרף", "מיעוט", "בחלב", "ומיעוט", "בדם", "מהו", "הכא", "ודאי", "(כיון)", "דתרי", "איסורי", "נינהו", "[וכיון", "דאין", "איסורן", "שוה]", "לא", "מצטרף", "או", "דלמא", "כיון", "(דאיסורן", "שוה)", "דקרבנן", "שוה", "מצטרף"]
def paragraph20 : List String := ["ואת\"ל", "כיון", "(דאיסורן", "שוה)", "דקרבנן", "שוה", "מצטרף", "מיעוט", "בחלב", "ומיעוט", "בעבודת", "כוכבים", "מהו", "הכא", "ודאי", "אין", "איסורן", "שוה", "ואין", "קרבנן", "שוה", "או", "דלמא", "כיון", "דאידי", "ואידי", "כרת", "הוא", "מצטרף", "תיקו"]

def words : List String := paragraph19 ++ paragraph20
inductive Test58 where | prohibition | offering | excision deriving DecidableEq
open Test58
abbrev fatBlood58 (t : Test58) := t ≠ prohibition
abbrev fatIdolatry58 (t : Test58) := t = excision

theorem textualCase (t : Test58) :
    ((words.drop 5).take 5 = ["מיעוט", "בחלב", "ומיעוט", "בדם", "מהו"] ∧
     (words.drop 27).take 3 = ["דקרבנן", "שוה", "מצטרף"]) ∧
    (fatBlood58 t ↔ t = offering ∨ t = excision) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Test58) :
    ((words.drop 37).take 6 = ["מיעוט", "בחלב", "ומיעוט", "בעבודת", "כוכבים", "מהו"] ∧
     (words.drop 53).take 7 = ["כיון", "דאידי", "ואידי", "כרת", "הוא", "מצטרף", "תיקו"]) ∧
    ((fatBlood58 t ∧ ¬ fatIdolatry58 t) ↔ t = offering) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThreeTestsForCombiningMinorities
