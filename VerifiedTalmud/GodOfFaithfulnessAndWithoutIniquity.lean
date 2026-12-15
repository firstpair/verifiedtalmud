import VerifiedTalmud.Catalog
/-! 11a:11–12. First flag: the person is righteous; second: he committed a light transgression. The righteous are punished for it in this world, as the wicked are in the World to Come. First flag: the person is wicked; second: he fulfilled a minor mitzva. The wicked are paid for it in this world. -/
namespace Talmud.GodOfFaithfulnessAndWithoutIniquity
open Catalog

def paragraph11 : List String := ["(דברים", "לב,", "ד)", "אל", "אמונה", "ואין", "עול", "אל", "אמונה", "כשם", "שנפרעין", "מן", "הרשעים", "לעולם", "הבא", "אפילו", "על", "עבירה", "קלה", "שעושין", "כך", "נפרעין", "מן", "הצדיקים", "בעולם", "הזה", "על", "עבירה", "קלה", "שעושין"]
def paragraph12 : List String := ["ואין", "עול", "כשם", "שמשלמין", "שכר", "לצדיקים", "לעולם", "הבא", "אפילו", "על", "מצוה", "קלה", "שעושין", "כך", "משלמין", "שכר", "לרשעים", "בעולם", "הזה", "אפילו", "על", "מצוה", "קלה", "שעושין"]

def words : List String := paragraph11 ++ paragraph12
abbrev punishedHere (righteous lightSin : Bool) : Bool := righteous && lightSin
abbrev rewardedHere (wicked minorMitzva : Bool) : Bool := wicked && minorMitzva

theorem textualCase (r : Bool) :
    ((words.drop 20).take 9 = ["כך", "נפרעין", "מן", "הצדיקים", "בעולם", "הזה", "על", "עבירה", "קלה"]) ∧
    (punishedHere true true = true ∧ punishedHere r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    ((words.drop 43).take 6 = ["כך", "משלמין", "שכר", "לרשעים", "בעולם", "הזה"]) ∧
    (rewardedHere true true = true ∧ rewardedHere w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GodOfFaithfulnessAndWithoutIniquity
