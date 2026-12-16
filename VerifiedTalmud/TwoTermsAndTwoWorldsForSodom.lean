import VerifiedTalmud.Catalog
/-! 109a:8. The homily uses the two expressions to address both present conduct and the future share. The second term, sinners, carries the future application in this exposition. -/
namespace Talmud.TwoTermsAndTwoWorldsForSodom
open Catalog

def words : List String := ["אנשי", "סדום", "אין", "להם", "חלק", "לעולם", "הבא", "וכו':", "ת\"ר", "אנשי", "סדום", "אין", "להן", "חלק", "לעולם", "הבא", "שנאמר", "(בראשית", "יג,", "יג)", "ואנשי", "סדום", "רעים", "וחטאים", "לה'", "מאד", "רעים", "בעוה\"ז", "וחטאים", "לעולם", "הבא"]

abbrev interpretation469 (sinners : Bool) := if sinners then "world to come" else "present world"

theorem textualCase  :
    ((words.drop 9).take 7 = ["אנשי", "סדום", "אין", "להן", "חלק", "לעולם", "הבא"] ∧
     (words.drop 20).take 4 = ["ואנשי", "סדום", "רעים", "וחטאים"]) ∧
    (interpretation469 false ≠ interpretation469 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 26).take 5 = ["רעים", "בעוה\"ז", "וחטאים", "לעולם", "הבא"]) ∧
    (interpretation469 s = "world to come" ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoTermsAndTwoWorldsForSodom
