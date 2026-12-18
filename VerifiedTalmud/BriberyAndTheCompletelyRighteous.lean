import VerifiedTalmud.Catalog
import VerifiedTalmud.BriberyBlindsEvenTheWise
/-! 105b:1. Compare the second clause of the baraita with the first on 105a:16. Track whether the warning applies in each exemplar, leaving the two consequences distinct. Read the language as a deadline in the baraita. A time bounded by the end of life need not be the time of the act. This models the rhetoric only. -/
namespace Talmud.BriberyAndTheCompletelyRighteous
open Catalog

def words : List String := ["אפילו", "צדיק", "גמור", "ולוקח", "שוחד", "אינו", "נפטר", "מן", "העולם", "בלא", "טירוף", "דעת"]

abbrev warning1668 (righteous took : Bool) := righteous && took

theorem textualCase (t : Bool) :
    ((words.drop 0).take 5 = ["אפילו", "צדיק", "גמור", "ולוקח", "שוחד"]) ∧
    (warning1668 true t = Talmud.BriberyBlindsEvenTheWise.blindHeart true t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a d : Nat) :
    ((words.drop 5).take 7 = ["אינו", "נפטר", "מן", "העולם", "בלא", "טירוף", "דעת"]) ∧
    (a < d → ∃ n : Nat, a < n ∧ n ≤ d) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨a+1, by omega, by omega⟩

end Talmud.BriberyAndTheCompletelyRighteous
