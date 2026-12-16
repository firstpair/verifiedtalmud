import VerifiedTalmud.Catalog
/-! 34a:19. Model only the minimum of two qualifying witnesses invoked by the speaker. Both cited numbers meet it, while zero and one fall short. Hold the original evidentiary count fixed. Even adding one qualifying observer to zero would not reach the cited minimum. The subsequent narrative describes a separate outcome. -/
namespace Talmud.TheLimitOfTheObserversAuthority
open Catalog

def words : List String := ["אבל", "מה", "אעשה", "שאין", "דמך", "מסור", "בידי", "שהרי", "אמרה", "תורה", "(דברים", "יז,", "ו)", "על", "פי", "שנים", "עדים", "או", "שלשה", "עדים", "יומת", "המת", "אלא", "המקום", "יפרע", "ממך", "אמרו", "לא", "זזו", "משם", "עד", "שנשכו", "נחש", "ומת"]

abbrev threshold271 (witnesses : Nat) := 2 ≤ witnesses

theorem textualCase (n : Nat) :
    ((words.drop 13).take 7 = ["על", "פי", "שנים", "עדים", "או", "שלשה", "עדים"]) ∧
    (threshold271 2 ∧ threshold271 3 ∧ (¬ threshold271 n ↔ n = 0 ∨ n = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold threshold271
  omega

theorem consequence (w extra : Nat) :
    ((words.drop 3).take 4 = ["שאין", "דמך", "מסור", "בידי"] ∧
     (words.drop 22).take 4 = ["אלא", "המקום", "יפרע", "ממך"]) ∧
    (w = 0 → extra ≤ 1 → ¬ threshold271 (w + extra)) := by
  refine ⟨by decide, ?_⟩
  unfold threshold271
  omega

end Talmud.TheLimitOfTheObserversAuthority
