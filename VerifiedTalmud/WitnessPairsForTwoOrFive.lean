import VerifiedTalmud.Catalog
/-! 20a:5. Record zero when the competing pairs do not establish one agreed count, following Beit Shammai for this case. Contrast the common positive lower bound on the same inputs. Interpret Beit Hillel by taking the greatest number of terms affirmed by both pairs. Test the inclusion property for every proposed count. -/
namespace Talmud.WitnessPairsForTwoOrFive
open Catalog

def words : List String := ["מתני׳", "מי", "שהיו", "שתי", "כיתי", "עדים", "מעידות", "אותו", "אלו", "מעידים", "שנזר", "שתים", "ואלו", "מעידים", "שנזר", "חמש", "ב\"ש", "אומרים", "נחלקה", "העדות", "ואין", "כאן", "נזירות", "וב\"ה", "אומרים", "יש", "בכלל", "חמש", "שתים", "שיהא", "נזיר", "שתים:"]

def common (a b : Nat) := min a b
def exactCount (a b : Nat) := if a = b then a else 0

theorem textualCase (a b : Nat) :
    ((words.drop 8).take 8 = ["אלו", "מעידים", "שנזר", "שתים", "ואלו", "מעידים", "שנזר", "חמש"] ∧
     (words.drop 16).take 7 = ["ב\"ש", "אומרים", "נחלקה", "העדות", "ואין", "כאן", "נזירות"]) ∧
    (exactCount 2 5 = 0 ∧ (0 < a → a < b → exactCount a b < common a b)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · intro ha hab
    simp only [common, exactCount, ite_eq_right (Nat.ne_of_lt hab)]
    omega

theorem consequence (a b n : Nat) :
    ((words.drop 23).take 9 = ["וב\"ה", "אומרים", "יש", "בכלל", "חמש", "שתים", "שיהא", "נזיר", "שתים:"]) ∧
    (common 2 5 = 2 ∧ (n ≤ common a b ↔ n ≤ a ∧ n ≤ b)) := by
  refine ⟨by decide, ?_⟩
  unfold common
  omega

end Talmud.WitnessPairsForTwoOrFive
