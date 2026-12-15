import VerifiedTalmud.Catalog
/-! 78b:6. He pays the double payment only, not four or five times. For an animal worth 10 sold whole he would pay 40 for a sheep; sold all but a hundredth, 20. The flags mark that he sold the whole animal and that he had no share in it. Only a thief who sold all of it and had no partnership in it pays four or five times. -/
namespace Talmud.SoldExceptOneHundredth
open Catalog

def words : List String := ["מתני׳", "מכרו", "חוץ", "מאחד", "ממאה", "שבו", "או", "שהיתה", "לו", "בו", "שותפות", "השוחט", "ונתנבלה", "בידו", "הנוחר", "והמעקר", "משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ארבעה", "וחמשה:"]

abbrev payment (wholeSold : Bool) (value : Nat) : Nat := if wholeSold then 4 * value else 2 * value
abbrev fourOrFive (soldWhole noPartner : Bool) : Bool := soldWhole && noPartner

theorem textualCase  :
    ((words.drop 1).take 5 = ["מכרו", "חוץ", "מאחד", "ממאה", "שבו"]) ∧
    (payment false 10 = 20 ∧ payment true 10 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s n : Bool) :
    ((words.drop 6).take 5 = ["או", "שהיתה", "לו", "בו", "שותפות"]) ∧
    (fourOrFive s n = true ↔ s = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.SoldExceptOneHundredth
