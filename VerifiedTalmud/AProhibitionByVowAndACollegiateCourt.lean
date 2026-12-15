import VerifiedTalmud.Catalog
/-! 25b:7. Restrict the model to the three separate cases listed, with the sage acting in the court in the latter two. The same reason is given for both proceedings. Test the two alternatives with exactly one proceeding present. -/
namespace Talmud.AProhibitionByVowAndACollegiateCourt
open Catalog

def words : List String := ["מתני׳", "החכם", "שאסר", "את", "האשה", "בנדר", "על", "בעלה", "הרי", "זה", "לא", "ישאנה", "מיאנה", "או", "שחלצה", "בפניו", "ישאנה", "מפני", "שהוא", "ב\"ד:"]

abbrev canMarry68 (vow refusal halitza : Bool) := !vow && (refusal || halitza)

theorem textualCase  :
    ((words.drop 1).take 11 = ["החכם", "שאסר", "את", "האשה", "בנדר", "על", "בעלה", "הרי", "זה", "לא", "ישאנה"]) ∧
    (canMarry68 true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 12).take 8 = ["מיאנה", "או", "שחלצה", "בפניו", "ישאנה", "מפני", "שהוא", "ב\"ד:"]) ∧
    (canMarry68 false r (!r) = true ∧ canMarry68 false (!r) r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AProhibitionByVowAndACollegiateCourt
