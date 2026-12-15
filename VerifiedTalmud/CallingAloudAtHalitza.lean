import VerifiedTalmud.Catalog
/-! 101b:5. Use the aligned explanation of the compressed derivation. Only those attending the halitza are considered subject to the response here. Examine only audibility, holding the words and occasion fixed. -/
namespace Talmud.CallingAloudAtHalitza
open Catalog

def words : List String := ["ואידך", "מונקרא", "נפקא"]

abbrev response (attends audible : Bool) := attends = true → audible = true

theorem textualCase (a v : Bool) :
    ((words.drop 0).take 3 = ["ואידך", "מונקרא", "נפקא"]) ∧
    (¬ response a v ↔ a = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 1).take 2 = ["מונקרא", "נפקא"]) ∧
    (response true v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CallingAloudAtHalitza
