import VerifiedTalmud.Catalog
/-! 12a:6. All the more. Witnesses. -/
namespace Talmud.RelyOnWitnesses
open Catalog

def words : List String := ["מאן", "דמתני", "לה", "אברייתא", "כל", "שכן", "אמתניתין", "ומאן", "דמתני", "לה", "אמתני'", "אבל", "אברייתא", "לא", "משום", "דמצי", "אמר", "לה", "אנא", "אעדים", "סמכי:"]

abbrev relied5578 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מאן", "דמתני", "לה", "אברייתא", "כל", "שכן", "אמתניתין"]) ∧
    (relied5578 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["אנא", "אעדים", "סמכי:"]) ∧
    (relied5578 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyOnWitnesses
