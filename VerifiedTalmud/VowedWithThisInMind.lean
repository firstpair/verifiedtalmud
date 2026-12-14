import VerifiedTalmud.Catalog
/-! 22b:11. The first flag marks a circumstance he had in mind when he vowed, the second that he regrets the vow because of it. Each time they asked whether he had vowed with that in mind, he said yes, so it could not open the vow. The flags are as above. A circumstance he had not foreseen and that makes him regret the vow, the principle the questions assume; the continuation is not modeled. -/
namespace Talmud.VowedWithThisInMind
open Catalog

def words : List String := ["רבי", "שמעון", "ברבי", "הוה", "ליה", "נדרא", "למישרא", "אתא", "לקמייהו", "דרבנן", "אמרי", "ליה", "נדרת", "אדעתא", "דהכי", "אמר", "אין", "אדעתא", "דהכי", "אין", "כמה", "זימנין"]

abbrev annul (foresaw regrets : Bool) := !foresaw && regrets

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 0).take 4 = ["רבי", "שמעון", "ברבי", "הוה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 12).take 5 = ["נדרת", "אדעתא", "דהכי", "אמר", "אין"]) ∧
    (annul true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 17).take 5 = ["אדעתא", "דהכי", "אין", "כמה", "זימנין"]) ∧
    (annul false true = true ∧ annul false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VowedWithThisInMind
