import VerifiedTalmud.Catalog
/-! 5b:5. For an offering within the prohibition assume late means culpably delayed. Coordinates are personal fault and continued fitness. Hold all other conditions of fitness fixed. -/
namespace Talmud.LiabilityForDelayAndTheOffering
open Catalog

def words : List String := ["(דברים", "כג,", "כב)", "ה'", "אלהיך", "אלו", "צדקות", "ומעשרות", "ובכור", "(דברים", "כג,", "כב)", "מעמך", "זה", "לקט", "שכחה", "ופאה", "(דברים", "כג,", "כב)", "והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"]

abbrev delayEffects (late otherwiseFit : Bool) := (late,otherwiseFit)

theorem textualCase (f : Bool) :
    ((words.drop 5).take 4 = ["אלו", "צדקות", "ומעשרות", "ובכור"] ∧
     (words.drop 12).take 5 = ["מעמך", "זה", "לקט", "שכחה", "ופאה"] ∧
     (words.drop 20).take 6 = ["והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"]) ∧
    (delayEffects true f = (true,true) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 20).take 6 = ["והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"]) ∧
    ((delayEffects true f).2 = (delayEffects false f).2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LiabilityForDelayAndTheOffering
