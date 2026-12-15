import VerifiedTalmud.Catalog
/-! 174a:13. Use ordered event times for payment and the first notice. This paragraph gives no decision about reimbursement. On a discrete timeline include the payment instant and exclude the notice instant. Such a time exists precisely for the order stated. -/
namespace Talmud.GuarantorPaysBeforeNotice
open Catalog

def words : List String := ["ההוא", "ערבא", "דיתמי", "דפרעיה", "למלוה", "מקמי", "דלודעינהו", "ליתמי"]

abbrev beforeNotice (paid told : Nat) := paid < told

theorem textualCase (p n : Nat) :
    ((words.drop 1).take 7 = ["ערבא", "דיתמי", "דפרעיה", "למלוה", "מקמי", "דלודעינהו", "ליתמי"]) ∧
    (beforeNotice p n → ¬ n ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold beforeNotice; omega

theorem consequence (p n : Nat) :
    ((words.drop 5).take 3 = ["מקמי", "דלודעינהו", "ליתמי"]) ∧
    (beforeNotice p n ↔ ∃ t, p ≤ t ∧ t < n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; exact ⟨p, Nat.le_refl _, h⟩
  · rintro ⟨t,h,g⟩; exact Nat.lt_of_le_of_lt h g

end Talmud.GuarantorPaysBeforeNotice
