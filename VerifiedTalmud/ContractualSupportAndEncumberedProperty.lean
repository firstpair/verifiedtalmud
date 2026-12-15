import VerifiedTalmud.Catalog
/-! 102b:10. Compare the daughters’ ordinary claim with the contractual claim of the wife’s daughter. The cited argument concerns the extent of recovery, leaving the separate writing question open. -/
namespace Talmud.ContractualSupportAndEncumberedProperty
open Catalog

def words : List String := ["תא", "שמע", "מתו", "בנותיהן", "ניזונות", "מנכסים", "בני", "חורין", "והיא", "ניזונת", "מנכסים", "משועבדים", "מפני", "שהיא", "כבעלת", "חוב"]

abbrev reachable59 (creditor sold : Bool) := creditor || !sold

theorem textualCase (s : Bool) :
    ((words.drop 3).take 5 = ["בנותיהן", "ניזונות", "מנכסים", "בני", "חורין"] ∧
     (words.drop 8).take 4 = ["והיא", "ניזונת", "מנכסים", "משועבדים"]) ∧
    (reachable59 false s ≠ reachable59 true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 12).take 4 = ["מפני", "שהיא", "כבעלת", "חוב"]) ∧
    (reachable59 false s = true → reachable59 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ContractualSupportAndEncumberedProperty
