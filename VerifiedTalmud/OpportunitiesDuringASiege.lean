import VerifiedTalmud.Catalog
/-! 71a:1. The catalog follows the spelling רב מרי here. No patronymic is explicit. True selects wine libation and false selects sexual assault. Opportunity expresses a concern, without asserting that an assault occurred. Test whether the same yes-or-no answer accounts for both assessments. -/
namespace Talmud.OpportunitiesDuringASiege
open Catalog

def words : List String := ["ורמינהי", "עיר", "שכבשוה", "כרקום", "כל", "כהנות", "שבתוכה", "פסולות", "אמר", "רב", "מרי", "לנסך", "אין", "פנאי", "לבעול", "יש", "פנאי:"]

abbrev opportunity (libation : Bool) := !libation

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 9).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 1).take 3 = ["עיר", "שכבשוה", "כרקום"] ∧
     (words.drop 8).take 9 = ["אמר", "רב", "מרי", "לנסך", "אין", "פנאי", "לבעול", "יש", "פנאי:"]) ∧
    (opportunity true = false ∧ opportunity false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 11).take 6 = ["לנסך", "אין", "פנאי", "לבעול", "יש", "פנאי:"]) ∧
    (¬ ∃ t : Bool, opportunity true = t ∧ opportunity false = t) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpportunitiesDuringASiege
