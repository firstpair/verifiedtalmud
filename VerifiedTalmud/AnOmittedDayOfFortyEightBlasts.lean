import VerifiedTalmud.Catalog
/-! 54a:10–11. Use the aligned explanation of twenty-one regular blasts and three per recitation in three shifts. Leave Eliezer ben Yaakov’s numbered identity open. Each variable counts recitations in one shift. This tests the maximum in the proposed example. -/
namespace Talmud.AnOmittedDayOfFortyEightBlasts
open Catalog

def paragraph10 : List String := ["ע\"ש", "שבתוך", "החג", "אצטריך", "ליה", "לאשמעינן", "כדרבי", "אליעזר", "בן", "יעקב", "אטו", "מי", "קאמר", "ליתני", "הא", "ולא", "ליתני", "הא", "ליתני", "הא", "וליתני", "הא", "תנא", "ושייר", "מאי", "שייר", "דהאי", "שייר"]
def paragraph11 : List String := ["שייר", "ערב", "הפסח"]

def words : List String := paragraph10 ++ paragraph11
abbrev total (a b c : Nat) := 21 + 3 * (a+b+c)

theorem textualCase  :
    ((words.drop 18).take 6 = ["ליתני", "הא", "וליתני", "הא", "תנא", "ושייר"] ∧
     (words.drop 28).take 3 = ["שייר", "ערב", "הפסח"]) ∧
    (total 3 3 3 = 48 ∧ total 3 3 3 - 21 = 27) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    ((words.drop 28).take 3 = ["שייר", "ערב", "הפסח"]) ∧
    (a ≤ 3 → b ≤ 3 → c ≤ 3 → (total a b c = 48 ↔ a = 3 ∧ b = 3 ∧ c = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.AnOmittedDayOfFortyEightBlasts
