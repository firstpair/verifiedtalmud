import VerifiedTalmud.Catalog
/-! 24b:11–12. Assume the sleeper remains under the garment due to cold. A heart barrier separates both head and heart from below. The first teacher permits recitation despite the objection about the heart. -/
namespace Talmud.NeckAndHeartBarriersForShema
open Catalog

def paragraph11 : List String := ["ת\"ר", "היה", "ישן", "בטליתו", "ואינו", "יכול", "להוציא", "את", "ראשו", "מפני", "הצנה", "חוצץ", "בטליתו", "על", "צוארו", "וקורא", "ק\"ש", "וי\"א", "על", "לבו"]
def paragraph12 : List String := ["ותנא", "קמא", "הרי", "לבו", "רואה", "את", "הערוה", "קסבר", "לבו", "רואה", "את", "הערוה", "מותר"]

def words : List String := paragraph11 ++ paragraph12
abbrev recite (requireHeart neck heart : Bool) := heart || (neck && !requireHeart)

theorem textualCase (n h : Bool) :
    ((words.drop 11).take 9 = ["חוצץ", "בטליתו", "על", "צוארו", "וקורא", "ק\"ש", "וי\"א", "על", "לבו"]) ∧
    (recite true n h ≠ recite false n h ↔ n = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 27).take 6 = ["קסבר", "לבו", "רואה", "את", "הערוה", "מותר"]) ∧
    (recite false true h = true ∧ recite true true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NeckAndHeartBarriersForShema
