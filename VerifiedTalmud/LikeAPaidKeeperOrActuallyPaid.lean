import VerifiedTalmud.Catalog
/-! 99b:17. Across three examples of spoiled work, the initial reading could impose liability even for unpaid work. The revised proof requires actual compensation. This tests the force of the quoted source alone. -/
namespace Talmud.LikeAPaidKeeperOrActuallyPaid
open Catalog

def words : List String := ["מיתיבי", "המוליך", "חטים", "לטחון", "ולא", "לתתן", "ועשאן", "סובין", "או", "מורסן", "קמח", "לנחתום", "ועשאו", "פת", "ניפולין", "בהמה", "לטבח", "וניבלה", "חייב", "מפני", "שהוא", "כנושא", "שכר", "אימא", "מפני", "שהוא", "נושא", "שכר"]

abbrev liable544 (corrected paid : Bool) := !corrected || paid
abbrev trades544 := ["miller","baker","butcher"]

theorem textualCase  :
    ((words.drop 1).take 3 = ["המוליך", "חטים", "לטחון"] ∧
     (words.drop 10).take 2 = ["קמח", "לנחתום"] ∧
     (words.drop 15).take 8 = ["בהמה", "לטבח", "וניבלה", "חייב", "מפני", "שהוא", "כנושא", "שכר"]) ∧
    (trades544.length = 3 ∧ liable544 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 23).take 5 = ["אימא", "מפני", "שהוא", "נושא", "שכר"]) ∧
    (liable544 false p ≠ liable544 true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LikeAPaidKeeperOrActuallyPaid
