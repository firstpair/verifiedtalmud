import VerifiedTalmud.Catalog
/-! 45b:9–10. The first flag marks idolatry, which has its source; the second the betrothed maiden, which still needs one. The three flags mark the links of the analogy: entrance to entrance, entrance to gate, gate to “your gates.” -/
namespace Talmud.DoorwayToGateByAnalogy
open Catalog

def paragraph9 : List String := ["אשכחן", "עבודת", "כוכבים", "נערה", "המאורסה", "מנא", "לן"]
def paragraph10 : List String := ["א\"ר", "אבהו", "גמר", "פתח", "מפתח", "ופתח", "משער", "ושער", "משעריך"]

def words : List String := paragraph9 ++ paragraph10
abbrev sourceFound (idolatry betrothedMaiden : Bool) := idolatry && !betrothedMaiden
abbrev analogyChain (doorToDoor doorToGate gateToYourGates : Bool) := doorToDoor && doorToGate && gateToYourGates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 3 = ["אבהו", "גמר", "פתח"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 7 = ["אשכחן", "עבודת", "כוכבים", "נערה", "המאורסה", "מנא", "לן"]) ∧
    (sourceFound true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["גמר", "פתח", "מפתח", "ופתח", "משער", "ושער", "משעריך"]) ∧
    (analogyChain true true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DoorwayToGateByAnalogy
