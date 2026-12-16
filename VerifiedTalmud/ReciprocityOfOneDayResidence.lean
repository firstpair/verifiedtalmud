import VerifiedTalmud.Catalog
/-! 19a:7. Use false for unwalled. Assuming the stay satisfies the one-day condition, the home category no longer controls. Changing both home and destination to their opposites reverses the resulting status under the same qualification. This gives the walled case by symmetry. -/
namespace Talmud.ReciprocityOfOneDayResidence
open Catalog

def words : List String := ["אשכחן", "פרוז", "מוקף", "מנא", "לן", "סברא", "הוא", "מדפרוז", "בן", "יומו", "קרוי", "פרוז", "מוקף", "בן", "יומו", "קרוי", "מוקף"]

abbrev status147 (home destination qualifies : Bool) := if qualifies then destination else home

theorem textualCase (home : Bool) :
    ((words.drop 7).take 5 = ["מדפרוז", "בן", "יומו", "קרוי", "פרוז"]) ∧
    (status147 home false true = false) := by
  refine ⟨by decide, ?_⟩
  cases home <;> decide

theorem consequence (h d q : Bool) :
    ((words.drop 12).take 5 = ["מוקף", "בן", "יומו", "קרוי", "מוקף"]) ∧
    (status147 (!h) (!d) q = !status147 h d q ∧ status147 false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> cases q <;> decide

end Talmud.ReciprocityOfOneDayResidence
