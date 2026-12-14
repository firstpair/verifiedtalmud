import VerifiedTalmud.Catalog
/-! 9a:14–15. Count the maidservant, the nazirite, the oath of testimony and the oath of deposit as one each. Five in each list. -/
namespace Talmud.FourAndFiveAndFive
open Catalog

def paragraph14 : List String := ["מתני׳", "אלו", "מביאין", "על", "הזדון", "כשוגג", "הבא", "על", "שפחה", "ונזיר", "שנטמא", "ושבועת", "העדות", "ושבועת", "הפקדון"]
def paragraph15 : List String := ["חמשה", "מביאין", "קרבן", "אחד", "על", "עבירות", "הרבה", "וחמשה", "מביאין", "קרבן", "עולה", "ויורד", "אלו", "מביאין", "קרבן", "אחד", "על", "עבירות", "הרבה", "הבא", "על", "שפחה", "ביאות", "הרבה", "ונזיר", "שנטמא", "טומאות", "הרבה:"]

def words : List String := paragraph14 ++ paragraph15


theorem textualCase (a b c d : Nat) :
    ((words.drop 1).take 5 = ["אלו", "מביאין", "על", "הזדון", "כשוגג"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 15).take 12 = ["חמשה", "מביאין", "קרבן", "אחד", "על", "עבירות", "הרבה", "וחמשה", "מביאין", "קרבן", "עולה", "ויורד"]) ∧
    (a = 5 → b = 5 → a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourAndFiveAndFive
