import VerifiedTalmud.Catalog
/-! 45a:7–8. Read the descending series as using the largest available positive number up to seven. For at least one available lamb, the difference from the full count is exactly the shortfall in supply. For positive supply, the increase from one additional lamb is one exactly below the stated full number. At and above seven the two counts agree. -/
namespace Talmud.TheDescendingNumberOfLambs
open Catalog

def paragraph7 : List String := ["ששה", "כבשים", "מה", "ת\"ל", "לפי", "שכתב", "בתורה", "שבעה", "ומנין", "שאם", "לא", "מצא", "שבעה", "יביא", "ששה", "ת\"ל", "ששה"]
def paragraph8 : List String := ["ומנין", "שאם", "לא", "מצא", "ששה", "יביא", "חמשה", "חמשה", "יביא", "ארבעה", "ארבעה", "יביא", "שלשה", "שלשה", "יביא", "שנים", "ואפילו", "אחד", "ת\"ל", "ולכבשים", "כאשר", "תשיג", "ידו"]

def words : List String := paragraph7 ++ paragraph8
def supplied (available : Nat) := min available 7

theorem textualCase (n : Nat) :
    ((words.drop 12).take 3 = ["שבעה", "יביא", "ששה"] ∧
     (words.drop 21).take 3 = ["ששה", "יביא", "חמשה"] ∧
     (words.drop 30).take 5 = ["שלשה", "יביא", "שנים", "ואפילו", "אחד"]) ∧
    (0 < n → 1 ≤ supplied n ∧ 7-supplied n = 7-n) := by
  refine ⟨by decide, ?_⟩
  unfold supplied
  omega

theorem consequence (n : Nat) :
    ((words.drop 24).take 6 = ["חמשה", "יביא", "ארבעה", "ארבעה", "יביא", "שלשה"] ∧
     (words.drop 36).take 4 = ["ולכבשים", "כאשר", "תשיג", "ידו"]) ∧
    (0 < n → ((supplied (n+1) = supplied n+1 ↔ n < 7) ∧ (supplied (n+1) = supplied n ↔ 7 ≤ n))) := by
  refine ⟨by decide, ?_⟩
  unfold supplied
  omega

end Talmud.TheDescendingNumberOfLambs
