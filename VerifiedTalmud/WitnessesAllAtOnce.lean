import VerifiedTalmud.Catalog
/-! 23b:11. Rabbi Meir holds that a litigant who claims to have witnesses must substantiate it; the Rabbis hold he need not. The flag marks Rabbi Meir’s view. Then all agree that he cannot disqualify them. The first flag marks one group, the second Rabbi Meir’s view. -/
namespace Talmud.WitnessesAllAtOnce
open Catalog

def words : List String := ["דר'", "מאיר", "סבר", "צריך", "לברר", "ורבנן", "סברי", "אינו", "צריך", "לברר", "אבל", "בכת", "אחת", "דברי", "הכל", "אין", "יכול", "לפוסלן"]

abbrev mustSubstantiate (meir : Bool) : Bool := meir
abbrev canDisqualify (together meir : Bool) : Bool := !together && !meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["מאיר", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 8 = ["סבר", "צריך", "לברר", "ורבנן", "סברי", "אינו", "צריך", "לברר"]) ∧
    (mustSubstantiate true = true ∧ mustSubstantiate false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 8 = ["אבל", "בכת", "אחת", "דברי", "הכל", "אין", "יכול", "לפוסלן"]) ∧
    (canDisqualify true m = false ∧ canDisqualify false true = false ∧ canDisqualify false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WitnessesAllAtOnce
