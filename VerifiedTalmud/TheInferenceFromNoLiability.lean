import VerifiedTalmud.Catalog
/-! 98a:1. Even assuming liability requires a prohibition, neither value for prohibition is excluded by the absence of liability alone. The answer adopts the permissive reading. The latter clause names liability and the earlier negates it. Parallel wording explains why the text need not separately mention permission. -/
namespace Talmud.TheInferenceFromNoLiability
open Catalog

def words : List String := ["הא", "איסורא", "איכא", "ה\"ה", "דאפילו", "איסורא", "נמי", "ליכא", "ואיידי", "דבעי", "למיתני", "סיפא", "אבל", "חייבין", "תנא", "נמי", "רישא", "אין", "חייבין"]

abbrev compatible325 (liable forbidden : Bool) := liable = true → forbidden = true

theorem textualCase (f : Bool) :
    ((words.drop 0).take 3 = ["הא", "איסורא", "איכא"] ∧
     (words.drop 4).take 4 = ["דאפילו", "איסורא", "נמי", "ליכא"]) ∧
    (compatible325 false f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 11).take 8 = ["סיפא", "אבל", "חייבין", "תנא", "נמי", "רישא", "אין", "חייבין"]) ∧
    (words.drop 11 = ["סיפא","אבל","חייבין","תנא","נמי","רישא","אין","חייבין"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInferenceFromNoLiability
