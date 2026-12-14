import VerifiedTalmud.Catalog
/-! 7b:1. The first flag marks the formula “I am ostracized (מנודה) from you”, the second Rabbi Akiva’s view. He holds it is language of distancing, and so a vow. The flags are as before. The Rabbis hold it is language of excommunication, not a vow. -/
namespace Talmud.IAmOstracizedFromYou
open Catalog

def words : List String := ["במנודה", "אני", "לך", "דרבי", "עקיבא", "סבר", "לישנא", "דנידויא", "הוא", "ורבנן", "סברי", "לישנא", "דמשמתנא", "הוא"]

abbrev isVow (menudehFormula akivaView : Bool) : Bool := menudehFormula && akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 3 = ["דרבי", "עקיבא", "סבר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 6 = ["דרבי", "עקיבא", "סבר", "לישנא", "דנידויא", "הוא"]) ∧
    (isVow true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["ורבנן", "סברי", "לישנא", "דמשמתנא", "הוא"]) ∧
    (isVow m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.IAmOstracizedFromYou
