import VerifiedTalmud.Catalog
/-! 40a:8. Model the mishnah’s historical valuation in common monetary units. The humiliation award depends on the parties. The loss component is the difference between the two assessments. Keep the fine equal across claimants. Comparing the resulting totals is equivalent to comparing the two variable components alone. -/
namespace Talmud.AssessedLossAndTheFixedFine
open Catalog

def words : List String := ["מתני׳", "איזהו", "בושת", "הכל", "לפי", "המבייש", "והמתבייש", "פגם", "רואין", "אותה", "כאילו", "היא", "שפחה", "נמכרת", "בשוק", "כמה", "היתה", "יפה", "וכמה", "היא", "יפה", "קנס", "שוה", "בכל", "אדם", "וכל", "שיש", "לו", "קצבה", "מן", "התורה", "שוה", "בכל", "אדם:"]

abbrev assessment172 (humiliation prior later fine : Nat) := humiliation + (prior-later) + fine

theorem textualCase (h p l f : Nat) :
    ((words.drop 1).take 6 = ["איזהו", "בושת", "הכל", "לפי", "המבייש", "והמתבייש"] ∧
     (words.drop 7).take 14 = ["פגם", "רואין", "אותה", "כאילו", "היא", "שפחה", "נמכרת", "בשוק", "כמה", "היתה", "יפה", "וכמה", "היא", "יפה"]) ∧
    (l ≤ p → assessment172 h p l f + l = h+p+f) := by
  refine ⟨by decide, ?_⟩
  unfold assessment172
  omega

theorem consequence (h p l k q m f : Nat) :
    ((words.drop 21).take 4 = ["קנס", "שוה", "בכל", "אדם"] ∧
     (words.drop 25).take 9 = ["וכל", "שיש", "לו", "קצבה", "מן", "התורה", "שוה", "בכל", "אדם:"]) ∧
    (assessment172 h p l f ≤ assessment172 k q m f ↔ h+(p-l) ≤ k+(q-m)) := by
  refine ⟨by decide, ?_⟩
  unfold assessment172
  omega

end Talmud.AssessedLossAndTheFixedFine
