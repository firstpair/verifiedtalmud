import VerifiedTalmud.Catalog
/-! 7a:14. The passive form is posed as a question. The active form is identified as the wording of the verse. On the aligned reading passive language would imply compulsion. Active language permits a voluntary interpretation without forcing it. -/
namespace Talmud.AbayesActiveAndPassivePaymentForms
open Catalog

def words : List String := ["א\"ל", "אביי", "מי", "כתיב", "ישולם", "ישלם", "כתיב", "מדעתו", "משמע"]

abbrev reader := «abaye»
abbrev forms := (words.drop 4).take 2
abbrev compatible (passive voluntary : Bool) := !passive || !voluntary

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["א\"ל", "אביי", "מי", "כתיב", "ישולם", "ישלם", "כתיב"]) ∧
    (reader = «abaye» ∧ forms = ["ישולם","ישלם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["ישלם", "כתיב", "מדעתו", "משמע"]) ∧
    (compatible true v ≠ compatible false v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AbayesActiveAndPassivePaymentForms
