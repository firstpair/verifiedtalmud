import VerifiedTalmud.Catalog
/-! 53b:17. The first student forgot and returned. In the surrounding dispute Beit Shammai requires this return even for forgetfulness, while Beit Hillel does not. Both schools require return after deliberate omission. The narrative outcome is not used as a premise for that rule. -/
namespace Talmud.TwoStudentsAndTheReturnToTheMeal
open Catalog

def words : List String := ["הנהו", "תרי", "תלמידי", "חד", "עביד", "בשוגג", "כב\"ש", "ואשכח", "ארנקא", "דדהבא", "וחד", "עביד", "במזיד", "כב\"ה", "ואכליה", "אריא"]

abbrev return140 (strict intentional : Bool) := strict || intentional

theorem textualCase  :
    ((words.drop 3).take 7 = ["חד", "עביד", "בשוגג", "כב\"ש", "ואשכח", "ארנקא", "דדהבא"]) ∧
    (return140 true false = true ∧ return140 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s i : Bool) :
    ((words.drop 10).take 6 = ["וחד", "עביד", "במזיד", "כב\"ה", "ואכליה", "אריא"]) ∧
    (return140 s true = true ∧ (return140 true i ≠ return140 false i ↔ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.TwoStudentsAndTheReturnToTheMeal
