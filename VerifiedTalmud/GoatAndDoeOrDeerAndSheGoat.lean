import VerifiedTalmud.Catalog
/-! 79b:10–11. The flags mark a deer father, a deer mother, and the view that the father’s species counts. With a deer mother, on every view one slaughters and covers the blood. The tanna who disputes with the Rabbis (ר״א) is left unnamed. With a deer father and a goat mother, covering depends on whether the father’s species counts: the Rabbis say cover, the other tanna says not. -/
namespace Talmud.GoatAndDoeOrDeerAndSheGoat
open Catalog

def paragraph10 : List String := ["במאי", "עסקינן", "אילימא", "בתייש", "הבא", "על", "הצבייה", "וילדה", "בין", "לרבנן", "בין", "לר\"א", "לשחוט", "וליכסי", "צבי", "ואפילו", "מקצת", "צבי"]
def paragraph11 : List String := ["אלא", "בצבי", "הבא", "על", "התיישה", "וילדה", "אי", "לרבנן", "לשחוט", "וליכסי", "אי", "לר\"א", "לשחוט", "ולא", "ליכסי"]

def words : List String := paragraph10 ++ paragraph11
abbrev mustCover (fatherDeer motherDeer concernFather : Bool) : Bool := motherDeer || (concernFather && fatherDeer)

theorem textualCase (c : Bool) :
    ((words.drop 3).take 4 = ["בתייש", "הבא", "על", "הצבייה"]) ∧
    (mustCover false true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 19).take 4 = ["בצבי", "הבא", "על", "התיישה"]) ∧
    (mustCover true false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GoatAndDoeOrDeerAndSheGoat
