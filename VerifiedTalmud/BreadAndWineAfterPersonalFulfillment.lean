import VerifiedTalmud.Catalog
/-! 29b:1. For both blessings the first proposal lets one discharge another’s obligation even without current enjoyment. In the alternative the blessing follows enjoyment. The issue is visible precisely when the speaker is no longer partaking. Leave the dilemma open here. -/
namespace Talmud.BreadAndWineAfterPersonalFulfillment
open Catalog

def words : List String := ["ברכת", "הלחם", "של", "מצה", "וברכת", "היין", "של", "קידוש", "היום", "מהו", "כיון", "דחובה", "הוא", "מפיק", "או", "דלמא", "ברכה", "לאו", "חובה", "היא"]

abbrev discharge214 (required enjoys : Bool) := required || enjoys

theorem textualCase (e : Bool) :
    ((words.drop 0).take 9 = ["ברכת", "הלחם", "של", "מצה", "וברכת", "היין", "של", "קידוש", "היום"] ∧
     (words.drop 10).take 4 = ["כיון", "דחובה", "הוא", "מפיק"]) ∧
    (discharge214 true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 14).take 6 = ["או", "דלמא", "ברכה", "לאו", "חובה", "היא"]) ∧
    (discharge214 true e ≠ discharge214 false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BreadAndWineAfterPersonalFulfillment
