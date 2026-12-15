import VerifiedTalmud.Catalog
/-! 13a:1. The first flag says he testified to sunrise, the second that he stood in the open. Standing in the open he saw mere rays of light, so both witnesses testify to before sunrise. Only if he said sunrise without standing in the open. -/
namespace Talmud.RaysOfLightBeforeSunrise
open Catalog

def words : List String := ["בתוך", "הנץ", "החמה", "בגילויי'", "הוה", "קאי", "וזהרורי", "בעלמא", "הוא", "דחזא", "קא", "משמע", "לן"]

abbrev testimonyHolds (saidSunrise inOpen : Bool) : Bool := !saidSunrise || inOpen

theorem textualCase (o : Bool) :
    ((words.drop 6).take 4 = ["וזהרורי", "בעלמא", "הוא", "דחזא"]) ∧
    (testimonyHolds true true = true ∧ testimonyHolds false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 3 = ["בתוך", "הנץ", "החמה"]) ∧
    (testimonyHolds s false = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RaysOfLightBeforeSunrise
