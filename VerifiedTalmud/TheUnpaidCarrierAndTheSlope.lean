import VerifiedTalmud.Catalog
/-! 83a:4. Model the objection before any special enactment. On the slope the denial is plausible. In this argument a paid guardian still owes payment despite it. Away from an incline the objection questions whether one can swear to due care. This is a challenge to the proposed oath, not a finding of actual negligence. -/
namespace Talmud.TheUnpaidCarrierAndTheSlope
open Catalog

def words : List String := ["בשלמא", "שומר", "חנם", "משתבע", "שלא", "פשע", "בה", "אלא", "שומר", "שכר", "אמאי", "משתבע", "כי", "לא", "פשע", "נמי", "בעי", "שלומי", "ואפילו", "שומר", "חנם", "נמי", "הא", "תינח", "במקום", "מדרון", "שלא", "במקום", "מדרון", "מי", "מצי", "משתבע", "שלא", "פשע"]

abbrev oath1556 (paid incline : Bool) := !paid && incline

theorem textualCase (p : Bool) :
    ((words.drop 1).take 6 = ["שומר", "חנם", "משתבע", "שלא", "פשע", "בה"] ∧
     (words.drop 8).take 10 = ["שומר", "שכר", "אמאי", "משתבע", "כי", "לא", "פשע", "נמי", "בעי", "שלומי"]) ∧
    (oath1556 p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 18).take 4 = ["ואפילו", "שומר", "חנם", "נמי"] ∧
     (words.drop 24).take 10 = ["במקום", "מדרון", "שלא", "במקום", "מדרון", "מי", "מצי", "משתבע", "שלא", "פשע"]) ∧
    (oath1556 p true ≠ oath1556 p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheUnpaidCarrierAndTheSlope
