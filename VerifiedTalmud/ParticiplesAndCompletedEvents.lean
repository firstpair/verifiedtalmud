import VerifiedTalmud.Catalog
/-! 19a:11. Rav Kahana reads both as past acts. The flag records whether the action must still be continuing. The two examples refute a universal requirement of continued action, leaving a past reading open for those who rebelled. -/
namespace Talmud.ParticiplesAndCompletedEvents
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "כהנא", "השתא", "דאמרת", "הפושעים", "דפשעי", "ואזלי", "אלא", "מעתה", "דכתיב", "המוציא", "והמעלה", "דמסיק", "ודמפיק", "הוא", "אלא", "דאסיק", "ואפיק", "הכי", "נמי", "דפשעי", "הוא"]

abbrev examples117 : List (String × Bool) := [("המוציא",false),("המעלה",false)]

theorem textualCase  :
    ((words.drop 12).take 2 = ["המוציא", "והמעלה"] ∧
     (words.drop 17).take 3 = ["אלא", "דאסיק", "ואפיק"]) ∧
    (examples117.map Prod.snd = [false,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["הכי", "נמי", "דפשעי", "הוא"]) ∧
    (¬ (∀ x ∈ examples117, x.2 = true)) := by
  refine ⟨by decide, ?_⟩
  intro h; have q := h ("המוציא",false) (by decide); contradiction

end Talmud.ParticiplesAndCompletedEvents
