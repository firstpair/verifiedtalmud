import VerifiedTalmud.Catalog
/-! 24a:6. The list shares one pair of negative predicates. Read the subsequent abbreviation as the mishnaic Rabbi Elazar following the aligned edition. Isolate Rabbi Elazar’s argument for these classes and assume the remaining conditions are met. -/
namespace Talmud.TheAlternativeMarriageArgument
open Catalog

def words : List String := ["איילונית", "וזקינה", "ושאינה", "ראויה", "לילד", "לא", "נוטלות", "כתובה", "ולא", "שותות", "ר\"א", "אומר", "יכול", "הוא", "לישא", "אשה", "אחרת", "ולפרות", "ולרבות", "הימנה"]

abbrev objection (alternative : Bool) := !alternative
abbrev canDrink (elazar alternative : Bool) := elazar && !objection alternative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 10).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 10 = ["איילונית", "וזקינה", "ושאינה", "ראויה", "לילד", "לא", "נוטלות", "כתובה", "ולא", "שותות"]) ∧
    ((words.drop 5).take 5 = ["לא","נוטלות","כתובה","ולא","שותות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 10).take 10 = ["ר\"א", "אומר", "יכול", "הוא", "לישא", "אשה", "אחרת", "ולפרות", "ולרבות", "הימנה"]) ∧
    (canDrink true a ≠ canDrink false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAlternativeMarriageArgument
