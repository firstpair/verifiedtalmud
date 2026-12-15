import VerifiedTalmud.Catalog
/-! 41a:11–12. The first flag says she was forbidden in the meantime, the second that the bar was later lifted. The baraita requires ḥalitza and forbids levirate marriage. Same flags. He argues she should revert to her first permitted status. The objector is Rav Hamnuna (¶10), left unnamed by the project convention for his two catalog entries. -/
namespace Talmud.PermittedForbiddenAndPermittedAgain
open Catalog

def paragraph11 : List String := ["ואחר", "כך", "מתה", "אשתו", "אחריו", "אותה", "יבמה", "חולצת", "ולא", "מתיבמת"]
def paragraph12 : List String := ["ואמאי", "תיהוי", "כיבמה", "שהותרה", "ונאסרה", "וחזרה", "והותרה", "תחזור", "להיתירה", "הראשון"]

def words : List String := paragraph11 ++ paragraph12
abbrev baraitaAllows (forbiddenMeanwhile revertedLater : Bool) : Bool := !(forbiddenMeanwhile || revertedLater)
abbrev objectorExpects (forbiddenMeanwhile revertedLater : Bool) : Bool := !forbiddenMeanwhile || revertedLater

theorem textualCase (r : Bool) :
    ((words.drop 5).take 5 = ["אותה", "יבמה", "חולצת", "ולא", "מתיבמת"]) ∧
    (baraitaAllows true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 17).take 3 = ["תחזור", "להיתירה", "הראשון"]) ∧
    (objectorExpects true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PermittedForbiddenAndPermittedAgain
