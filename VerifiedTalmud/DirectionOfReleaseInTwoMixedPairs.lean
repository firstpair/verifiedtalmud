import VerifiedTalmud.Catalog
/-! 110a:8–9. For release by intercourse alone use zero for the minor, one for the deaf woman and two for the fully competent counterpart in the respective pairs. These numbers are labels. The competent woman releases her deaf co-wife and the adult releases the minor. The reverse fails in both comparisons. -/
namespace Talmud.DirectionOfReleaseInTwoMixedPairs
open Catalog

def paragraph8 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "לשתי", "יתומות", "קטנות", "ומת", "ביאתה", "או", "חליצתה", "של", "אחת", "מהם", "פוטרת", "צרתה", "וכן", "שתי", "חרשות", "קטנה", "וחרשת", "אין", "ביאת", "אחת", "מהן", "פוטרת", "צרתה"]
def paragraph9 : List String := ["פקחת", "וחרשת", "ביאת", "הפקחת", "פוטרת", "החרשת", "ואין", "ביאת", "החרשת", "פוטרת", "את", "הפקחת", "גדולה", "וקטנה", "ביאת", "הגדולה", "פוטרת", "הקטנה", "ואין", "ביאת", "הקטנה", "פוטרת", "הגדולה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev releases68 (actor other : Nat) := actor = other ∨ actor = 2

theorem textualCase  :
    ((words.drop 4).take 3 = ["לשתי", "יתומות", "קטנות"] ∧
     (words.drop 16).take 11 = ["וכן", "שתי", "חרשות", "קטנה", "וחרשת", "אין", "ביאת", "אחת", "מהן", "פוטרת", "צרתה"]) ∧
    (releases68 0 0 ∧ releases68 1 1 ∧ ¬ releases68 0 1 ∧ ¬ releases68 1 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 29).take 10 = ["ביאת", "הפקחת", "פוטרת", "החרשת", "ואין", "ביאת", "החרשת", "פוטרת", "את", "הפקחת"] ∧
     (words.drop 41).take 9 = ["ביאת", "הגדולה", "פוטרת", "הקטנה", "ואין", "ביאת", "הקטנה", "פוטרת", "הגדולה:"]) ∧
    (a ≤ 2 → b ≤ 2 → ((releases68 a b ∧ ¬ releases68 b a) ↔ a = 2 ∧ b < 2)) := by
  refine ⟨by decide, ?_⟩
  unfold releases68
  omega

end Talmud.DirectionOfReleaseInTwoMixedPairs
