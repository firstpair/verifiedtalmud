import VerifiedTalmud.Catalog
/-! 9b:17. Two accounts of how Delilah recognized a truthful answer. -/
namespace Talmud.DelilahRecognizes
open Catalog

def words : List String := ["ותרא", "דלילה", "כי", "הגיד", "לה", "את", "כל", "לבו", "מנא", "ידעה", "א\"ר", "חנין", "א\"ר", "ניכרין", "דברי", "אמת", "אביי", "אמר", "ידעה", "בו", "באותו", "צדיק", "דלא", "מפיק", "שם", "שמים", "לבטלה", "כיון", "דאמר", "(שופטים", "טז,", "יז)", "נזיר", "אלהים", "אני", "אמרה", "השתא", "ודאי", "קושטא", "קאמר"]

def evidence (p q : Person) :=
  if q ≠ «delilah» then [] else if p = «rav» then (words.drop 13).take 3 else
  if p = «abaye» then (words.drop 32).take 3 else []
theorem distinction : evidence «rav» «delilah» = ["ניכרין","דברי","אמת"] ∧
    evidence «abaye» «delilah» = ["נזיר","אלהים","אני"] ∧ words[1]? = some "דלילה" := by decide
theorem reason (p : Person) : "אלהים" ∈ evidence p «delilah» ↔ p = «abaye» := by
  by_cases a : p = «abaye»
  · subst p; decide
  by_cases b : p = «rav»
  · subst p; decide
  simp [evidence,a,b]
theorem order : (words.drop 22).take 5 = ["דלא","מפיק","שם","שמים","לבטלה"] ∧
    words.drop 32 = evidence «abaye» «delilah» ++ ["אמרה","השתא","ודאי","קושטא","קאמר"] := by decide

end Talmud.DelilahRecognizes
