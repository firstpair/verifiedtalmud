import VerifiedTalmud.Catalog
/-! 41a:2. Assume the brother marries the sister and dies under the conditions stated. Record the duty of halitza and availability of levirate marriage in that order. The sister in the divorce case is exempt from both. Compare either case with its counterpart. -/
namespace Talmud.TwoSistersAndTheSurvivingObligation
open Catalog

def words : List String := ["מתני׳", "החולץ", "ליבמתו", "ונשא", "אחיו", "את", "אחותה", "ומת", "חולצת", "ולא", "מתיבמת", "וכן", "המגרש", "את", "אשתו", "ונשא", "אחיו", "את", "אחותה", "ומת", "הרי", "זו", "פטורה"]

abbrev options (priorHalitza : Bool) := (priorHalitza,false)

theorem textualCase  :
    ((words.drop 1).take 2 = ["החולץ", "ליבמתו"] ∧
     (words.drop 8).take 3 = ["חולצת", "ולא", "מתיבמת"]) ∧
    ((options true).1 = true ∧ (options true).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 11).take 4 = ["וכן", "המגרש", "את", "אשתו"] ∧
     (words.drop 20).take 3 = ["הרי", "זו", "פטורה"]) ∧
    ((options h).1 ≠ (options (!h)).1 ∧ (options h).2 = (options (!h)).2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoSistersAndTheSurvivingObligation
