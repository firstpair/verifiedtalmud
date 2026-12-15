import VerifiedTalmud.Catalog
/-! 63b:3–4. Model the inclusive reading of Leviticus 22:27 for designation. Count birth as day one. Check only this timing condition on consecutive days. -/
namespace Talmud.EarlyConsecrationOfTheSentGoat
open Catalog

def paragraph3 : List String := ["ולה'", "להוציא", "הוא", "ורמינהו", "(ויקרא", "כב,", "כז)", "ירצה", "לקרבן", "אשה", "לה'", "אלו", "אישים"]
def paragraph4 : List String := ["מנין", "שלא", "יקדישנו", "מחוסר", "זמן", "ת\"ל", "קרבן", "לה'", "לרבות", "שעיר", "המשתלח"]

def words : List String := paragraph3 ++ paragraph4
abbrev premature (day : Nat) (altar sent : Bool) : Prop := day < 8 ∧ (altar = true ∨ sent = true)

theorem textualCase (n : Nat) :
    ((words.drop 7).take 6 = ["ירצה", "לקרבן", "אשה", "לה'", "אלו", "אישים"] ∧
     (words.drop 13).take 11 = ["מנין", "שלא", "יקדישנו", "מחוסר", "זמן", "ת\"ל", "קרבן", "לה'", "לרבות", "שעיר", "המשתלח"]) ∧
    (premature n true false ↔ premature n false true) := by
  refine ⟨by decide, ?_⟩
  simp [premature]

theorem consequence  :
    ((words.drop 19).take 5 = ["קרבן", "לה'", "לרבות", "שעיר", "המשתלח"]) ∧
    (premature 7 false true ∧ ¬ premature 8 false true) := by
  refine ⟨by decide, ?_⟩
  simp [premature]

end Talmud.EarlyConsecrationOfTheSentGoat
