import VerifiedTalmud.Catalog
/-! 65b:6. True identifies the buyer. Until the money arrives the seller alone may benefit. Only the buyer may benefit while the debt remains outstanding. -/
namespace Talmud.FieldIncomeBeforeFinalPayment
open Catalog

def words : List String := ["פעמים", "מוכר", "מותר", "ולוקח", "אסור", "דאמר", "ליה", "לכי", "מייתית", "קני", "פעמים", "שהלוקח", "מותר", "ומוכר", "אסור", "דאמר", "ליה", "קני", "מעכשיו", "וזוזאי", "ליהוו", "הלואה", "גבך"]

abbrev income514 (immediate buyer : Bool) := immediate == buyer

theorem textualCase (b : Bool) :
    ((words.drop 5).take 5 = ["דאמר", "ליה", "לכי", "מייתית", "קני"]) ∧
    (income514 false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 17).take 6 = ["קני", "מעכשיו", "וזוזאי", "ליהוו", "הלואה", "גבך"]) ∧
    (income514 true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FieldIncomeBeforeFinalPayment
