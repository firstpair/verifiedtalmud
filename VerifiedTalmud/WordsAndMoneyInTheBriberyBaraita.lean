import VerifiedTalmud.Catalog
/-! 105b:8. The baraita includes a favor conveyed through speech. The additional category matters when the payment test would find nothing. Both expressions retain the same negative command. The contrast is between the noun for bribery in the verse and the proposed noun for profit. -/
namespace Talmud.WordsAndMoneyInTheBriberyBaraita
open Catalog

def words : List String := ["ת\"ר", "(שמות", "כג,", "ח)", "ושוחד", "לא", "תקח", "אינו", "צריך", "לומר", "שוחד", "ממון", "אלא", "אפילו", "שוחד", "דברים", "נמי", "אסור", "מדלא", "כתיב", "בצע", "לא", "תקח", "היכי", "דמי", "שוחד", "דברים"]

abbrev prohibited174 (money wordsOnly : Bool) := money || wordsOnly

theorem textualCase (m w : Bool) :
    ((words.drop 7).take 11 = ["אינו", "צריך", "לומר", "שוחד", "ממון", "אלא", "אפילו", "שוחד", "דברים", "נמי", "אסור"]) ∧
    (prohibited174 m w ≠ m ↔ m = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence  :
    ((words.drop 4).take 3 = ["ושוחד", "לא", "תקח"] ∧
     (words.drop 18).take 5 = ["מדלא", "כתיב", "בצע", "לא", "תקח"]) ∧
    ((words.filter (· == "תקח")).length = 2 ∧ words[4]? = some "ושוחד" ∧ words[20]? = some "בצע") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WordsAndMoneyInTheBriberyBaraita
