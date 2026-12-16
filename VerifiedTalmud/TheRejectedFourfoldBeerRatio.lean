import VerifiedTalmud.Catalog
/-! 29b:6–7. Use quarter-log units. With wine fixed at two units the proposed fourfold rule would first allow beer at eight units. A morning cup and an evening cup suffice in the reply. With a quarter-log per cup the rejected analogy excludes six additional integer quantities. -/
namespace Talmud.TheRejectedFourfoldBeerRatio
open Catalog

def paragraph6 : List String := ["וקתני", "סיפא", "ושאר", "כל", "המשקין", "ברביעית", "וכל", "השופכין", "ברביעית", "מדהתם", "על", "חד", "ארבע", "הכא", "נמי", "על", "חד", "ארבע"]
def paragraph7 : List String := ["ולא", "היא", "התם", "הוא", "דבציר", "מהכי", "לא", "חשיב", "אבל", "הכא", "לא", "דעבידי", "אינשי", "דשתו", "כסא", "בצפרא", "וכסא", "בפניא", "וסמכי", "עילויהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev scaled166 (wine beer : Nat) := 4*wine ≤ beer
abbrev cups166 (beer : Nat) := 2 ≤ beer

theorem textualCase (b : Nat) :
    ((words.drop 9).take 9 = ["מדהתם", "על", "חד", "ארבע", "הכא", "נמי", "על", "חד", "ארבע"]) ∧
    (scaled166 2 b ↔ 8 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold scaled166
  omega

theorem consequence (b : Nat) :
    ((words.drop 18).take 2 = ["ולא", "היא"] ∧
     (words.drop 32).take 6 = ["כסא", "בצפרא", "וכסא", "בפניא", "וסמכי", "עילויהו"]) ∧
    ((cups166 b ∧ ¬ scaled166 2 b) ↔ 2 ≤ b ∧ b ≤ 7) := by
  refine ⟨by decide, ?_⟩
  unfold cups166 scaled166
  omega

end Talmud.TheRejectedFourfoldBeerRatio
