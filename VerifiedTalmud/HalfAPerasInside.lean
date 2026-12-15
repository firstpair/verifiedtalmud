import VerifiedTalmud.Catalog
/-! 109b:7–8. Amounts are counted in olive-bulks: one who burns an olive-bulk outside is liable, though half a peras is burned inside each time. The flags mark an act of sacrificial burning and a non-priest. Burning half a peras is itself sacrificial burning, so a non-priest who does it is not exempt. -/
namespace Talmud.HalfAPerasInside
open Catalog

def paragraph7 : List String := ["גמ'", "ת\"ר", "המקטיר", "כזית", "בחוץ", "חייב", "חצי", "פרס", "בפנים", "פטור"]
def paragraph8 : List String := ["קס\"ד", "מאי", "פטור", "פטור", "זר", "אמאי", "הקטרה", "היא"]

def words : List String := paragraph7 ++ paragraph8
abbrev liableOutside (oliveBulks : Nat) : Bool := decide (oliveBulks ≥ 1)
abbrev nonPriestExempt (sacrificialBurning nonPriest : Bool) : Bool := !(sacrificialBurning && nonPriest)

theorem textualCase  :
    ((words.drop 2).take 4 = ["המקטיר", "כזית", "בחוץ", "חייב"]) ∧
    (liableOutside 1 = true ∧ liableOutside 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["פטור", "זר", "אמאי", "הקטרה", "היא"]) ∧
    (nonPriestExempt true true = false ∧ nonPriestExempt false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfAPerasInside
