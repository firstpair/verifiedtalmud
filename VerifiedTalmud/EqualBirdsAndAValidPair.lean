import VerifiedTalmud.Catalog
/-! 62b:8. Model only the count and equality of the purification birds. Assume all other requirements. Use an unequal pair as the witness allowed by the repeated singular. -/
namespace Talmud.EqualBirdsAndAValidPair
open Catalog

def words : List String := ["(ותנן)", "נמי", "גבי", "מצורע", "כי", "האי", "גוונא", "(ויקרא", "יד,", "ד)", "צפרים", "מיעוט", "צפרים", "(שנים)", "מה", "תלמוד", "לומר", "שתי", "שיהיו", "שתיהן", "שוות", "ומנין", "שאע\"פ", "שאינן", "שוות", "כשרות", "תלמוד", "לומר", "צפור", "צפור", "ריבה"]

abbrev ideal (count : Nat) (equal : Bool) := count = 2 ∧ equal = true
abbrev valid (count : Nat) := count = 2

theorem textualCase (n : Nat) (e : Bool) (h : ideal n e) :
    ((words.drop 14).take 7 = ["מה", "תלמוד", "לומר", "שתי", "שיהיו", "שתיהן", "שוות"]) ∧
    (valid n) := by
  refine ⟨by decide, ?_⟩
  exact h.1

theorem consequence  :
    ((words.drop 21).take 10 = ["ומנין", "שאע\"פ", "שאינן", "שוות", "כשרות", "תלמוד", "לומר", "צפור", "צפור", "ריבה"]) ∧
    (valid 2 ∧ ¬ ideal 2 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EqualBirdsAndAValidPair
