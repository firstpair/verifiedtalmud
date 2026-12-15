import VerifiedTalmud.Catalog
/-! 54a:14–15. Count distinct new relationships in the hypothetical, each adding one prohibition for the brother. The second objection appeals to kinship arising automatically. Track only whether either stated distinguishing ground remains. -/
namespace Talmud.TwoObjectionsToKinshipAnalogies
open Catalog

def paragraph14 : List String := ["מה", "לאשת", "אח", "שכן", "בידו", "לרבות", "דאי", "בעי", "מקדש", "ואזיל", "כי", "אלפא"]
def paragraph15 : List String := ["אלא", "אתיא", "מאחות", "אב", "ואחות", "אם", "דכתיב", "(ויקרא", "כ,", "יט)", "וערות", "אחות", "אמך", "ואחות", "אביך", "לא", "תגלה", "כי", "את", "שארו", "הערה", "איכא", "למיפרך", "מה", "לאחות", "אב", "ואחות", "אם", "שכן", "איסור", "הבא", "מאליו"]

def words : List String := paragraph14 ++ paragraph15
abbrev distinctGround (expandable automatic : Bool) := expandable || automatic

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["מה", "לאשת", "אח", "שכן", "בידו", "לרבות"] ∧
     (words.drop 6).take 6 = ["דאי", "בעי", "מקדש", "ואזיל", "כי", "אלפא"]) ∧
    (n + 1000 > n ∧ n + 1000 - n = 1000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    ((words.drop 12).take 6 = ["אלא", "אתיא", "מאחות", "אב", "ואחות", "אם"] ∧
     (words.drop 35).take 9 = ["מה", "לאחות", "אב", "ואחות", "אם", "שכן", "איסור", "הבא", "מאליו"]) ∧
    (distinctGround false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoObjectionsToKinshipAnalogies
