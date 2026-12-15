import VerifiedTalmud.Catalog
/-! 6a:9. Restrict to the five listed grounds for withholding teruma in this setting. They are alternatives. Track refusal by each spouse separately and the stated intervening relations. No broader entitlement is inferred. -/
namespace Talmud.FiveGroundsForWithholdingTeruma
open Catalog

def words : List String := ["מתני׳", "ואלו", "אסורות", "מלאכול", "בתרומה", "האומרת", "טמאה", "אני", "לך", "ושבאו", "עדים", "שהיא", "טמאה", "והאומרת", "איני", "שותה", "ושבעלה", "אינו", "רוצה", "להשקותה", "ושבעלה", "בא", "עליה", "בדרך"]

abbrev barred (admission witnesses refusal husbandRefuses relations : Bool) := admission || witnesses || refusal || husbandRefuses || relations

theorem textualCase (w r h s : Bool) :
    ((words.drop 5).take 8 = ["האומרת", "טמאה", "אני", "לך", "ושבאו", "עדים", "שהיא", "טמאה"]) ∧
    (barred true w r h s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> cases h <;> cases s <;> decide

theorem consequence (r h s : Bool) :
    ((words.drop 13).take 11 = ["והאומרת", "איני", "שותה", "ושבעלה", "אינו", "רוצה", "להשקותה", "ושבעלה", "בא", "עליה", "בדרך"]) ∧
    (barred false false r h s = false ↔ r = false ∧ h = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> cases s <;> decide

end Talmud.FiveGroundsForWithholdingTeruma
