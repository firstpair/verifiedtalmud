import VerifiedTalmud.Catalog
import VerifiedTalmud.MembraneFromAWoundInTheGullet
/-! 43b:1. Rabba asks about the practical difference at 43a:13. In the aligned explanation the exterior is already red and the interior shows red only with injury. Compare the two observations with his inspection rule. The exterior alone gives the same observation in both cases. An unreddened interior is the distinguishing negative in this model. -/
namespace Talmud.ClawingAndTheInsideInspection
open Catalog

def words : List String := ["לספק", "דרוסה"]

abbrev visible1628 (inside injury : Bool) := !inside || injury
def inPassage (p : Person) : Bool := [«rabbah-b-nachmani»].contains p

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 2 = ["לספק", "דרוסה"]) ∧
    (visible1628 i true ≠ visible1628 i false ↔ Talmud.MembraneFromAWoundInTheGullet.inspect i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 2 = ["לספק", "דרוסה"]) ∧
    (visible1628 false h ≠ visible1628 true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ClawingAndTheInsideInspection
