import VerifiedTalmud.Catalog
/-! 23b:17. Fix an actual burning and assume no other defect. The instruction against burning remains in place. Test discharge by this act alone, using the non-nullification asserted in the proposed proof. -/
namespace Talmud.HandfulMixedWithAnotherRemainder
open Catalog

def words : List String := ["ת\"ש", "נתערב", "קומצה", "בשירים", "של", "חברתה", "לא", "יקטיר", "ואם", "הקטיר", "עלתה", "לבעלים", "והא", "הכא", "דלא", "הוי", "מבטל", "כבטיל", "ולא", "קא", "מבטלי", "ליה", "שירים", "לקומץ"]

abbrev discharged (burned nullified : Bool) := burned && !nullified

theorem textualCase (n : Bool) :
    ((words.drop 1).take 11 = ["נתערב", "קומצה", "בשירים", "של", "חברתה", "לא", "יקטיר", "ואם", "הקטיר", "עלתה", "לבעלים"]) ∧
    (discharged true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (b : Bool) :
    ((words.drop 18).take 6 = ["ולא", "קא", "מבטלי", "ליה", "שירים", "לקומץ"]) ∧
    (discharged b false = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HandfulMixedWithAnotherRemainder
