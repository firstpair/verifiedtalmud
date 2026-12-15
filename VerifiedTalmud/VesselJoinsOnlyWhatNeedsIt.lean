import VerifiedTalmud.Catalog
/-! 24a:3–4. Only what needs a vessel to be sanctified, such as the two half-tenths of a meal offering, is joined by the vessel. The flags mark that the item needs a vessel and that it lies in one. Nothing imparts impurity through its airspace except an earthenware vessel, so a finger of one who immersed that day, held between the halves without touching, does nothing. The first flag marks earthenware, the second impurity through the air. -/
namespace Talmud.VesselJoinsOnlyWhatNeedsIt
open Catalog

def paragraph3 : List String := ["א\"ל", "צריך", "לכלי", "כלי", "מצרפו", "אין", "צריך", "לכלי", "אין", "כלי", "מצרפו"]
def paragraph4 : List String := ["הושיט", "טבול", "יום", "את", "אצבעו", "ביניהן", "מהו", "אמר", "להו", "אין", "לך", "דבר", "שמטמא", "מאוירו", "אלא", "כלי", "חרס", "בלבד"]

def words : List String := paragraph3 ++ paragraph4
abbrev vesselJoins (needsVessel inVessel : Bool) : Bool := needsVessel && inVessel
abbrev airImpure (earthenware viaAir : Bool) : Bool := earthenware && viaAir

theorem textualCase  :
    ((words.drop 1).take 10 = ["צריך", "לכלי", "כלי", "מצרפו", "אין", "צריך", "לכלי", "אין", "כלי", "מצרפו"]) ∧
    (vesselJoins true true = true ∧ vesselJoins false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 20).take 9 = ["אין", "לך", "דבר", "שמטמא", "מאוירו", "אלא", "כלי", "חרס", "בלבד"]) ∧
    (airImpure false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VesselJoinsOnlyWhatNeedsIt
