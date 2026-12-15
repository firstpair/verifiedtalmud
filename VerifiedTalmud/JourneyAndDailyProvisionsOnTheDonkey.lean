import VerifiedTalmud.Catalog
/-! 65a:10–12. Count days of human provisions alone. The baraita distinguishes the whole trip from the first day. Assume a fixed provision unit per person per day. This comparison leaves the question about the jug and the rental fee open. -/
namespace Talmud.JourneyAndDailyProvisionsOnTheDonkey
open Catalog

def paragraph10 : List String := ["השוכר", "את", "החמור", "להביא", "עליה", "יין", "נסך", "שכרו", "אסור:", "הא", "תו", "ל\"ל", "היינו", "רישא", "סיפא", "איצטריכא", "ליה", "שכרה", "לישב", "עליה", "אע\"פ", "שהניח", "עובד", "כוכבים", "לגינו", "עליה", "שכרו", "מותר"]
def paragraph11 : List String := ["למימרא", "דלגין", "לאו", "דינא", "הוא", "לאותוביה"]
def paragraph12 : List String := ["ורמינהי", "השוכר", "את", "החמור", "שוכר", "מניח", "עליה", "כסותו", "ולגינתו", "ומזונותיו", "של", "אותו", "הדרך", "מכאן", "ואילך", "חמר", "מעכב", "עליו", "חמר", "מניח", "עליה", "שעורים", "ותבן", "ומזונותיו", "של", "אותו", "היום", "מכאן", "ואילך", "שוכר", "מעכב", "עליו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev allowance (renter : Bool) (journey : Nat) := if renter then journey else 1

theorem textualCase (d : Nat) :
    ((words.drop 38).take 9 = ["שוכר", "מניח", "עליה", "כסותו", "ולגינתו", "ומזונותיו", "של", "אותו", "הדרך"] ∧
     (words.drop 52).take 9 = ["חמר", "מניח", "עליה", "שעורים", "ותבן", "ומזונותיו", "של", "אותו", "היום"]) ∧
    (allowance true d > allowance false d ↔ 1 < d) := by
  refine ⟨by decide, ?_⟩
  change d > 1 ↔ 1 < d; omega

theorem consequence (n d : Nat) :
    ((words.drop 47).take 5 = ["מכאן", "ואילך", "חמר", "מעכב", "עליו"] ∧
     (words.drop 61).take 5 = ["מכאן", "ואילך", "שוכר", "מעכב", "עליו"]) ∧
    ((n ≤ allowance true d ∧ allowance false d < n) ↔ 2 ≤ n ∧ n ≤ d) := by
  refine ⟨by decide, ?_⟩
  change (n ≤ d ∧ 1 < n) ↔ 2 ≤ n ∧ n ≤ d; omega

end Talmud.JourneyAndDailyProvisionsOnTheDonkey
