import VerifiedTalmud.Catalog
/-! 171b:5. Compare the rejected partial-only rule with the permission extending to complete payment. Use positive payments bounded by the debt. -/
namespace Talmud.ReceiptForCompletePayment
open Catalog

def words : List String := ["ולא", "היא", "אפי'", "אכוליה", "כתבינן"]

abbrev full53 (paid debt : Nat) := paid = debt
abbrev narrow53 (paid debt : Nat) := 0 < paid ∧ paid < debt
abbrev expanded53 (paid debt : Nat) := 0 < paid ∧ paid ≤ debt

theorem textualCase (p d : Nat) :
    ((words.drop 0).take 5 = ["ולא", "היא", "אפי'", "אכוליה", "כתבינן"]) ∧
    ((expanded53 p d ∧ ¬ narrow53 p d) ↔ 0 < p ∧ full53 p d) := by
  refine ⟨by decide, ?_⟩
  unfold expanded53 narrow53 full53
  omega

theorem consequence (p d : Nat) :
    ((words.drop 2).take 3 = ["אפי'", "אכוליה", "כתבינן"]) ∧
    (narrow53 p d → expanded53 p d) := by
  refine ⟨by decide, ?_⟩
  unfold narrow53 expanded53
  omega

end Talmud.ReceiptForCompletePayment
