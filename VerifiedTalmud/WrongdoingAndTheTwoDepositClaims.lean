import VerifiedTalmud.Catalog
/-! 37a:10–11. The initial reply distinguishes robbery by wrongdoing. The next objection compares two deposit cases within the same category. Scale the stated one-maneh case in a common denomination. The excess is an arithmetic difference, not a classification as a fine. -/
namespace Talmud.WrongdoingAndTheTwoDepositClaims
open Catalog

def paragraph10 : List String := ["א\"ל", "פקדון", "אגזל", "קא", "רמי", "גזל", "דעבד", "איסורא", "קנסוהו", "רבנן", "פקדון", "דלא", "עבד", "איסורא", "לא", "קנסוהו", "רבנן"]
def paragraph11 : List String := ["ורמי", "פקדון", "אפקדון", "ורמי", "גזל", "אגזל", "פקדון", "אפקדון", "דקתני", "רישא", "או", "אביו", "של", "אחד", "מכם", "הפקיד", "אצלי", "מנה", "ואיני", "יודע", "איזה", "הוא", "נותן", "לזה", "מנה", "ולזה", "מנה", "ורמינהי", "שנים", "שהפקידו", "וכו'"]

def words : List String := paragraph10 ++ paragraph11
abbrev fine76 (wrong : Bool) := wrong = true

theorem textualCase  :
    ((words.drop 5).take 5 = ["גזל", "דעבד", "איסורא", "קנסוהו", "רבנן"] ∧
     (words.drop 10).take 7 = ["פקדון", "דלא", "עבד", "איסורא", "לא", "קנסוהו", "רבנן"]) ∧
    (fine76 true ∧ ¬ fine76 false ∧ paragraph11.take 3 = ["ורמי","פקדון","אפקדון"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Nat) :
    ((words.drop 32).take 12 = ["הפקיד", "אצלי", "מנה", "ואיני", "יודע", "איזה", "הוא", "נותן", "לזה", "מנה", "ולזה", "מנה"]) ∧
    ((m + m) - m = m ∧ (0 < m → m < m + m)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WrongdoingAndTheTwoDepositClaims
