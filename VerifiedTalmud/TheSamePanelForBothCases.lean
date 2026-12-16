import VerifiedTalmud.Catalog
/-! 15a:13–14. The explicit female case supplies the first panel size. Absence of a derivation for the male case is represented as unknown. The comparison extends the same twenty-three judges to the second case for the person and the animal. -/
namespace Talmud.TheSamePanelForBothCases
open Catalog

def paragraph13 : List String := ["דיני", "נפשות", "כו':", "קא", "פסיק", "ותני", "ל\"ש", "רובע", "זכר", "ול\"ש", "רובע", "נקבה", "בשלמא", "רובע", "נקבה", "דכתיב", "(ויקרא", "כ,", "טז)", "והרגת", "את", "האשה", "ואת", "הבהמה", "אלא", "רובע", "זכר", "מנא", "לן"]
def paragraph14 : List String := ["דכתיב", "(שמות", "כב,", "יח)", "כל", "שוכב", "עם", "בהמה", "מות", "יומת", "אם", "אינו", "ענין", "לשוכב", "תניהו", "ענין", "לנשכב", "ואפקיה", "רחמנא", "בלשון", "שוכב", "לאקושי", "נשכב", "לשוכב", "מה", "שוכב", "הוא", "ובהמתו", "בעשרי'", "ושלשה", "אף", "נשכב", "הוא", "ובהמתו", "בעשרים", "ושלשה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev judges357 (extension second : Bool) := if second && !extension then none else some 23

theorem textualCase  :
    ((words.drop 6).take 6 = ["ל\"ש", "רובע", "זכר", "ול\"ש", "רובע", "נקבה"] ∧
     (words.drop 24).take 5 = ["אלא", "רובע", "זכר", "מנא", "לן"]) ∧
    (judges357 false false = some 23 ∧ judges357 false true = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 39).take 7 = ["אם", "אינו", "ענין", "לשוכב", "תניהו", "ענין", "לנשכב"] ∧
     (words.drop 59).take 6 = ["אף", "נשכב", "הוא", "ובהמתו", "בעשרים", "ושלשה:"]) ∧
    (judges357 true s = some 23) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheSamePanelForBothCases
