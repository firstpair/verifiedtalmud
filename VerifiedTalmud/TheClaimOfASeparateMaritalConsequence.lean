import VerifiedTalmud.Catalog
/-! 41a:16–17. The same earlier partner is already excluded. A prohibited relative supplies the other answer. Hold the other facts fixed. Compare the two exclusive statuses discussed with respect to this possible purpose of the testimony. -/
namespace Talmud.TheClaimOfASeparateMaritalConsequence
open Catalog

def paragraph16 : List String := ["והא", "יכולין", "לומר", "לאוסרה", "על", "בועלה", "שני", "באנו", "שזינתה", "מבועל", "ראשון", "אי", "נמי", "שזינתה", "מקרוביה"]
def paragraph17 : List String := ["מאי", "שנא", "נערה", "מאורסה", "דנקט", "אפילו", "נשואה", "נמי", "אין", "אלא", "אפילו", "האי", "דלא", "יתבא", "תותיה", "יכולין", "לומר", "לאוסרה", "על", "בעלה", "באנו"]

def words : List String := paragraph16 ++ paragraph17
abbrev newEffect64 (already relative : Bool) := !already && !relative
abbrev husband64 (betrothed married : Bool) := betrothed || married

theorem textualCase (a r : Bool) :
    ((words.drop 3).take 5 = ["לאוסרה", "על", "בועלה", "שני", "באנו"] ∧
     (words.drop 8).take 7 = ["שזינתה", "מבועל", "ראשון", "אי", "נמי", "שזינתה", "מקרוביה"]) ∧
    (newEffect64 a r = false ↔ a = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (b : Bool) :
    ((words.drop 20).take 3 = ["אפילו", "נשואה", "נמי"] ∧
     (words.drop 30).take 6 = ["יכולין", "לומר", "לאוסרה", "על", "בעלה", "באנו"]) ∧
    (husband64 b (!b) = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheClaimOfASeparateMaritalConsequence
