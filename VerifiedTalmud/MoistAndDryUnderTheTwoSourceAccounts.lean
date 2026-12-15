import VerifiedTalmud.Catalog
/-! 35b:24. With a single source, the rule in this case applies to moist and dry blood. The model compares only Rav and Levi. The objection compares the second source to fluids that impart impurity only when moist. The dry case separates the predictions. This models the challenge, not a final ruling. -/
namespace Talmud.MoistAndDryUnderTheTwoSourceAccounts
open Catalog

def words : List String := ["בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "מטמא", "לח", "ויבש", "אלא", "ללוי", "דאמר", "שני", "מעינות", "הן", "אמאי", "מטמא", "לח", "ויבש"]

abbrev sources (p : Person) := if p = «rav» then 1 else 2
abbrev predicted (p : Person) (moist : Bool) := decide (sources p = 1) || moist

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["לרב"]) else
  if p = «levi-b-sisi» then decide ((words.drop 12).take 1 = ["ללוי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 1).take 10 = ["לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "מטמא", "לח", "ויבש"]) ∧
    (sources «rav» = 1 ∧ predicted «rav» m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 12).take 9 = ["ללוי", "דאמר", "שני", "מעינות", "הן", "אמאי", "מטמא", "לח", "ויבש"]) ∧
    (sources «levi-b-sisi» = 2 ∧ (predicted «rav» m ≠ predicted «levi-b-sisi» m ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MoistAndDryUnderTheTwoSourceAccounts
