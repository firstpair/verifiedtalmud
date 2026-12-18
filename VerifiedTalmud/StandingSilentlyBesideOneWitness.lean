import VerifiedTalmud.Catalog
/-! 31a:6. The staged presence suggests a second witness. Restrict the comparison to false testimony and this deliberate misrepresentation. Count genuine witnesses before adding one apparent witness. The staged participant supplies no testimony. -/
namespace Talmud.StandingSilentlyBesideOneWitness
open Catalog

def words : List String := ["האי", "מדבר", "שקר", "תרחק", "נפקא", "הא", "ודאי", "שקורי", "קא", "משקר", "ורחמנא", "אמר", "(שמות", "כ,", "יב)", "לא", "תענה", "ברעך", "עד", "שקר", "אלא", "כגון", "דאמר", "ליה", "ודאי", "חד", "סהדא", "אית", "לי", "ותא", "אתה", "קום", "התם", "ולא", "תימא", "ולא", "מידי", "דהא", "לא", "מפקת", "מפומך", "שקרא", "אפי'", "הכי", "אסור", "משום", "שנאמר", "מדבר", "שקר", "תרחק"]

abbrev barred1940 (falseWords staged : Bool) := falseWords || staged

theorem textualCase (w s : Bool) :
    ((words.drop 15).take 5 = ["לא", "תענה", "ברעך", "עד", "שקר"] ∧
     (words.drop 31).take 6 = ["קום", "התם", "ולא", "תימא", "ולא", "מידי"]) ∧
    (barred1940 w s ≠ w ↔ w = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (n : Nat) :
    ((words.drop 24).take 5 = ["ודאי", "חד", "סהדא", "אית", "לי"] ∧
     (words.drop 37).take 5 = ["דהא", "לא", "מפקת", "מפומך", "שקרא"] ∧
     (words.drop 42).take 3 = ["אפי'", "הכי", "אסור"]) ∧
    (n < 2 ∧ 2 ≤ n+1 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StandingSilentlyBesideOneWitness
