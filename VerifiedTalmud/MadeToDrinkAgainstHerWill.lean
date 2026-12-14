import VerifiedTalmud.Catalog
/-! 19b:1. Both conditions are needed: the scroll has been erased and she refuses. Without erasure the rule does not apply. -/
namespace Talmud.MadeToDrinkAgainstHerWill
open Catalog

def words : List String := ["ת\"ר", "והשקה", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "והשקה", "שאם", "נמחקה", "מגילה", "ואומרת", "איני", "שותה", "מערערין", "אותה", "ומשקין", "אותה", "בעל", "כרחה", "דברי", "רבי", "עקיבא"]

abbrev forced (scrollErased refuses : Bool) := scrollErased && refuses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 3 = ["דברי", "רבי", "עקיבא"]) else
  false

theorem textualCase (e r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["נמחקה", "מגילה", "ואומרת", "איני", "שותה"]) ∧
    (forced e r = true ↔ e = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 4 = ["ומשקין", "אותה", "בעל", "כרחה"]) ∧
    (forced false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MadeToDrinkAgainstHerWill
