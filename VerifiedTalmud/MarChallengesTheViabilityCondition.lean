import VerifiedTalmud.Catalog
/-! 3a:17. His example attributes sanctity despite lack of viability. This refutes a proposed universal necessity of viability. The comparison tests a logical implication only. It does not resolve the separate ownership question. -/
namespace Talmud.MarChallengesTheViabilityCondition
open Catalog

def words : List String := ["מתקיף", "לה", "מר", "בר", "רב", "אשי", "מאי", "שנא", "מנפלים", "דאף", "על", "גב", "דלאו", "בני", "חיותא", "נינהו", "קדשי", "דאמר", "מר", "(שמות", "יג,", "יב)", "פטר", "שגר", "בהמה", "שגר", "בבהמה"]

abbrev requiresLife (viable sacred : Bool) := !sacred || viable

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 2).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 6).take 3 = ["מאי", "שנא", "מנפלים"] ∧
     (words.drop 12).take 5 = ["דלאו", "בני", "חיותא", "נינהו", "קדשי"]) ∧
    (requiresLife false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v s : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 9).take 8 = ["דאף", "על", "גב", "דלאו", "בני", "חיותא", "נינהו", "קדשי"]) ∧
    (requiresLife v s = false ↔ s = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.MarChallengesTheViabilityCondition
