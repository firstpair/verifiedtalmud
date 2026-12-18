import VerifiedTalmud.Catalog
import VerifiedTalmud.SignetRingOnTheHand
/-! 62a:14. The aligned discussion identifies Rabbi Meir’s liability ruling as the target. Use the two customary ways of wearing a ring in the later answer at 62a:16. For an item that is no ornament of the wearer, the later answer supplies a customary way of transporting it. This addresses only the atypical manner objection. -/
namespace Talmud.IsWearingTheRingAtypical
open Catalog

def words : List String := ["והא", "הוצאה", "כלאחר", "יד", "היא"]

abbrev usual1724 := Talmud.SignetRingOnTheHand.usualCarrying
def inPassage (p : Person) : Bool := [«rabbi-meir»].contains p

theorem textualCase (own spouse : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["והא", "הוצאה", "כלאחר", "יד", "היא"]) ∧
    (usual1724 own spouse = false ↔ own = false ∧ spouse = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> cases spouse <;> decide

theorem consequence (own : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["הוצאה", "כלאחר", "יד", "היא"]) ∧
    (usual1724 own true ≠ usual1724 own false ↔ own = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

end Talmud.IsWearingTheRingAtypical
