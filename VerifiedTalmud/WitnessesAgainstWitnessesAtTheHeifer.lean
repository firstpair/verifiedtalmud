import VerifiedTalmud.Catalog
/-! 47a:16–17. Fate 0 is grazing with the herd, 1 burial in its place. Found before its neck was broken, it goes to graze; afterwards it is buried, since it atoned for the doubt. The killer is executed in either case. The numbers are witnesses who say they saw the killer and those who deny it. One against one, or one against two, they break the neck; two against one, they do not. -/
namespace Talmud.WitnessesAgainstWitnessesAtTheHeifer
open Catalog

def paragraph16 : List String := ["מתני׳", "נמצא", "ההורג", "עד", "שלא", "נערפה", "העגלה", "תצא", "ותרעה", "בעדר", "משנערפה", "העגלה", "תקבר", "במקומה", "שעל", "ספק", "באתה", "מתחילתה", "כיפרה", "ספיקה", "והלכה", "לה", "נערפה", "העגלה", "ואחר", "כך", "נמצא", "ההורג", "הרי", "זה", "יהרג"]
def paragraph17 : List String := ["עד", "אחד", "אומר", "ראיתי", "את", "ההורג", "ועד", "אחד", "אומר", "לא", "ראית", "אשה", "אומרת", "ראיתי", "ואשה", "אומרת", "לא", "ראית", "היו", "עורפין", "עד", "אחד", "אומר", "ראיתי", "ושנים", "אומרים", "לא", "ראית", "היו", "עורפין", "שנים", "אומרים", "ראינו", "ואחד", "אומר", "להן", "לא", "ראיתם", "לא", "היו", "עורפין"]

def words : List String := paragraph16 ++ paragraph17
abbrev heiferFate (killerFoundBefore : Bool) : Nat := if killerFoundBefore then 0 else 1
abbrev breakNeck (saw denied : Nat) : Bool := decide (saw < 2) && decide (0 < denied)

theorem textualCase  :
    ((words.drop 7).take 3 = ["תצא", "ותרעה", "בעדר"]) ∧
    (heiferFate true = 0 ∧ heiferFate false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 6 = ["ושנים", "אומרים", "לא", "ראית", "היו", "עורפין"]) ∧
    (breakNeck 1 1 = true ∧ breakNeck 1 2 = true ∧ breakNeck 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesAgainstWitnessesAtTheHeifer
