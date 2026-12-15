import VerifiedTalmud.Catalog
/-! 104a:9. Sort the three distinct letters of each word by the usual 22-letter order. Qof, resh and shin occupy 19–21, while alef, mem and tav occupy 1, 13 and 22. Encode falsehood first as common but unstable and truth second as uncommon but enduring. Restrict the comparison to these two portraits. -/
namespace Talmud.NeighboringLettersAndStableBases
open Catalog

def words : List String := ["שי\"ן", "שקר", "תי\"ו", "אמת", "מאי", "טעמא", "שקר", "מקרבן", "מיליה", "אמת", "מרחקא", "מיליה", "שיקרא", "שכיח", "קושטא", "לא", "שכיח", "ומ\"ט", "שיקרא", "אחדא", "כרעיה", "קאי", "ואמת", "מלבן", "לבוניה", "קושטא", "קאי", "שיקרא", "לא", "קאי"]

abbrev clustered (a b c : Nat) := c = a + 2 ∧ b = a + 1
abbrev portraits := [(true,false),(false,true)]

theorem textualCase  :
    ((words.drop 6).take 6 = ["שקר", "מקרבן", "מיליה", "אמת", "מרחקא", "מיליה"]) ∧
    (clustered 19 20 21 ∧ ¬ clustered 1 13 22) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (common stable : Bool) :
    ((words.drop 12).take 5 = ["שיקרא", "שכיח", "קושטא", "לא", "שכיח"] ∧
     (words.drop 25).take 5 = ["קושטא", "קאי", "שיקרא", "לא", "קאי"]) ∧
    ((common,stable) ∈ portraits ↔ common ≠ stable) := by
  refine ⟨by decide, ?_⟩
  cases common <;> cases stable <;> decide

end Talmud.NeighboringLettersAndStableBases
