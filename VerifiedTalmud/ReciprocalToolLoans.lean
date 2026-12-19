import VerifiedTalmud.Catalog
/-! 24a:4–5. At one-for-one exchange, identify when the alternative of using tools beyond two to fill a shortage would make a purchase. The Mishnah leaves the short category as it was. The objection supposes that access to one borrowed tool ends. Only someone with exactly one of that type crosses the two-tool threshold. The reply does not adopt this as a reason to rebalance. -/
namespace Talmud.ReciprocalToolLoans
open Catalog

def paragraph4 : List String := ["היה", "לו", "מין", "אחד", "[וכו']:", "פשיטא", "כי", "היכי", "דסגי", "ליה", "עד", "השתא", "השתא", "נמי", "סגי", "ליה"]
def paragraph5 : List String := ["מהו", "דתימא", "עד", "האידנא", "דהוה", "ליה", "לאושולי", "הוה", "מושלי", "ליה", "השתא", "דליכא", "דמשיל", "ליה", "לא", "קמ\"ל:"]

def words : List String := paragraph4 ++ paragraph5
def buyIfBalancing (many few : Nat) := min (many - 2) (2 - few)
def effective (own : Nat) (canBorrow : Bool) := own + if canBorrow then 1 else 0

theorem textualCase (many few : Nat) :
    ((words.drop 0).take 4 = ["היה", "לו", "מין", "אחד"] ∧
     (words.drop 6).take 10 = ["כי", "היכי", "דסגי", "ליה", "עד", "השתא", "השתא", "נמי", "סגי", "ליה"]) ∧
    (0 < buyIfBalancing many few ↔ 2 < many ∧ few < 2) := by
  refine ⟨by decide, ?_⟩
  unfold buyIfBalancing
  omega

theorem consequence (n : Nat) :
    ((words.drop 18).take 8 = ["עד", "האידנא", "דהוה", "ליה", "לאושולי", "הוה", "מושלי", "ליה"] ∧
     (words.drop 26).take 6 = ["השתא", "דליכא", "דמשיל", "ליה", "לא", "קמ\"ל:"]) ∧
    ((effective n true ≥ 2 ∧ effective n false < 2) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [effective]
  omega

end Talmud.ReciprocalToolLoans
