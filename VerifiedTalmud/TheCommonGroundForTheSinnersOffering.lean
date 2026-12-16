import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoUsesOfTheBringingVerb
/-! 60b:4. Represent the proposed transfer from removal of a handful to bringing near as a conditional. Its authority is a premise of the argument. Only a case sharing the handful requirement while lacking the bringing requirement contradicts the conditional. -/
namespace Talmud.TheCommonGroundForTheSinnersOffering
open Catalog

def words : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "ששוו", "לקמיצה", "ושוו", "להגשה", "אף", "אני", "אביא", "מנחת", "חוטא", "ששוה", "להן", "לקמיצה", "תשוה", "להן", "להגשה"]

abbrev bridge104 (handful near : Bool) := !handful || near

abbrev parallelWords := (words.drop 0).take 23

theorem textualCase (n : Bool) :
    ((words.drop 12).take 7 = ["הצד", "השוה", "שבהן", "ששוו", "לקמיצה", "ושוו", "להגשה"] ∧
     (words.drop 19).take 5 = ["אף", "אני", "אביא", "מנחת", "חוטא"] ∧
     parallelWords = ((Talmud.TwoUsesOfTheBringingVerb.paragraph9).drop 0).take 23) ∧
    (bridge104 true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (h n : Bool) :
    ((words.drop 22).take 8 = ["מנחת", "חוטא", "ששוה", "להן", "לקמיצה", "תשוה", "להן", "להגשה"]) ∧
    (bridge104 h n = false ↔ h = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

end Talmud.TheCommonGroundForTheSinnersOffering
