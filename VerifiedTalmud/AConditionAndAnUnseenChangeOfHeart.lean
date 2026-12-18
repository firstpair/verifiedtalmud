import VerifiedTalmud.Catalog
/-! 49b:4. True denotes righteous. Model the possibility of a relevant inward change as an additional route to the requested status. The model does not assert that the change occurred. Consider separate hypothetical betrothals. Allow repentance for one and an inward turn to idolatry for the other. -/
namespace Talmud.AConditionAndAnUnseenChangeOfHeart
open Catalog

def words : List String := ["על", "מנת", "שאני", "צדיק", "אפילו", "רשע", "גמור", "מקודשת", "שמא", "הרהר", "תשובה", "בדעתו", "על", "מנת", "שאני", "רשע", "אפילו", "צדיק", "גמור", "מקודשת", "שמא", "הרהר", "דבר", "עבודת", "כוכבים", "בדעתו"]

abbrev possible1961 (prior target change : Bool) := (prior == target) || change

theorem textualCase (p c : Bool) :
    ((words.drop 0).take 12 = ["על", "מנת", "שאני", "צדיק", "אפילו", "רשע", "גמור", "מקודשת", "שמא", "הרהר", "תשובה", "בדעתו"]) ∧
    (possible1961 p true c ≠ possible1961 p true false ↔ p = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p r i : Bool) :
    ((words.drop 12).take 14 = ["על", "מנת", "שאני", "רשע", "אפילו", "צדיק", "גמור", "מקודשת", "שמא", "הרהר", "דבר", "עבודת", "כוכבים", "בדעתו"]) ∧
    ((possible1961 p true r && possible1961 p false i) = true ↔ ((p = true ∧ i = true) ∨ (p = false ∧ r = true))) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> cases i <;> decide

end Talmud.AConditionAndAnUnseenChangeOfHeart
