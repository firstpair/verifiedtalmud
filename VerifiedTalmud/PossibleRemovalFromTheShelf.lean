import VerifiedTalmud.Catalog
/-! 4b:1. The alternative route avoids the garment. It matters only if displacement is established and a fall would entail contact. With displacement and contact on a fall fixed, compare the shelf and basket. The difference requires an alternative route for the shelf alone. -/
namespace Talmud.PossibleRemovalFromTheShelf
open Catalog

def words : List String := ["שאני", "אומר", "אדם", "טהור", "נכנס", "לשם", "ונטלה"]

abbrev infer2011 (moved contactOnFall safeRemoval : Bool) := moved && contactOnFall && !safeRemoval

theorem textualCase (m c : Bool) :
    ((words.drop 0).take 7 = ["שאני", "אומר", "אדם", "טהור", "נכנס", "לשם", "ונטלה"]) ∧
    (infer2011 m c false ≠ infer2011 m c true ↔ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 2).take 5 = ["אדם", "טהור", "נכנס", "לשם", "ונטלה"]) ∧
    ((!infer2011 true true s && infer2011 true true b) = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.PossibleRemovalFromTheShelf
