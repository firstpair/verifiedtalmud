import VerifiedTalmud.Catalog
/-! 53a:9–11. The triple tests three possible restrictions on a fine. They require absence of a greater punishment, total destruction, or substantial loss respectively. Impurity and libation pass opposite tests in the first two positions. Requiring a large loss fits both initial examples and misses the smaller loss from mixing teruma. This is the hypothetical restriction rejected by teaching the third case. -/
namespace Talmud.ThreeFinesAndThreePossibleDistinctions
open Catalog

def paragraph9 : List String := ["צריכא", "דאי", "אשמעינן", "מטמא", "משום", "דלא", "קים", "ליה", "בדרבה", "מיניה", "אבל", "מנסך", "דקים", "ליה", "בדרבה", "מיניה", "אימא", "לא"]
def paragraph10 : List String := ["ואי", "אשמעינן", "מנסך", "משום", "דקא", "מפסיד", "ליה", "לגמרי", "אבל", "מטמא", "דלא", "מפסיד", "ליה", "לגמרי", "אימא", "לא"]
def paragraph11 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דהפסד", "מרובה", "אבל", "מדמע", "דהפסד", "מועט", "אימא", "לא", "צריכא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev cases1389 (greater total large : Bool) := (!greater,total,large)

theorem textualCase  :
    ((words.drop 3).take 7 = ["מטמא", "משום", "דלא", "קים", "ליה", "בדרבה", "מיניה"] ∧
     (words.drop 20).take 6 = ["מנסך", "משום", "דקא", "מפסיד", "ליה", "לגמרי"]) ∧
    (cases1389 false false true = (true,false,true) ∧ cases1389 true true true = (false,true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g t : Bool) :
    ((words.drop 38).take 10 = ["משום", "דהפסד", "מרובה", "אבל", "מדמע", "דהפסד", "מועט", "אימא", "לא", "צריכא"]) ∧
    ((cases1389 false false true).2.2 = true ∧ (cases1389 true true true).2.2 = true ∧ (cases1389 g t false).2.2 = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases t <;> decide

end Talmud.ThreeFinesAndThreePossibleDistinctions
