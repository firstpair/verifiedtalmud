import VerifiedTalmud.Catalog
/-! 4b:4. The exchange is asserted as certain. A mere supposition would not supply this argument’s factual premise. Given the exchange, the argument uses restraint in the rabbinic case to infer restraint in the Torah case. The model tracks the premises of this inference. -/
namespace Talmud.ExchangeAsFactInShimonReading
open Catalog

def words : List String := ["ותיהוי", "נמי", "ר\"ש", "מי", "קתני", "שאני", "אומר", "החליפו", "מפני", "שמחליפין", "קתני", "דודאי", "מחליפין", "ומה", "בדרבנן", "לא", "שביק", "התירא", "ואכיל", "איסורא", "בדאורייתא", "לא", "כ\"ש"]

abbrev supportsInference (certain rabbinicRestraint : Bool) := certain && rabbinicRestraint

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ותיהוי", "נמי", "ר\"ש"] ∧
     (words.drop 8).take 5 = ["מפני", "שמחליפין", "קתני", "דודאי", "מחליפין"]) ∧
    (supportsInference false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 9 = ["בדרבנן", "לא", "שביק", "התירא", "ואכיל", "איסורא", "בדאורייתא", "לא", "כ\"ש"]) ∧
    (supportsInference true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ExchangeAsFactInShimonReading
