import VerifiedTalmud.Catalog
/-! 99b:10. One pair carries the two arrangements of bread and the other the two bowls. The advance party removes the old items with the same division. Distinct assignments require two priests in each of four groups. -/
namespace Talmud.TheTwoTeamsForTheWeeklyExchange
open Catalog

def words : List String := ["וארבעה", "כהנים", "נכנסין", "שנים", "בידם", "שני", "סדרים", "ושנים", "בידם", "שני", "בזיכין", "וארבעה", "מקדימין", "לפניהם", "שנים", "ליטול", "שני", "סדרים", "ושנים", "ליטול", "שני", "בזיכין"]

abbrev team724 (bread bowls : Nat) := bread + bowls

theorem textualCase  :
    ((words.drop 0).take 11 = ["וארבעה", "כהנים", "נכנסין", "שנים", "בידם", "שני", "סדרים", "ושנים", "בידם", "שני", "בזיכין"]) ∧
    (team724 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c d : Nat) :
    ((words.drop 11).take 11 = ["וארבעה", "מקדימין", "לפניהם", "שנים", "ליטול", "שני", "סדרים", "ושנים", "ליטול", "שני", "בזיכין"]) ∧
    (2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 8 ≤ team724 a b + team724 c d) := by
  refine ⟨by decide, ?_⟩
  unfold team724
  omega

end Talmud.TheTwoTeamsForTheWeeklyExchange
