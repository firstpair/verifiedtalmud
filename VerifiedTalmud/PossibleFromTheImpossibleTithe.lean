import VerifiedTalmud.Catalog
/-! 18b:4–5. The flags mark that the animal is an offspring and that its mother was a tithe animal. Ravina adds this offspring to the limitation. He is left unnamed because the catalog cannot yet tell the Ravinas apart. The flags mark that the source case is possible and that the target is possible. One may not derive a possible case from an impossible one, so the derivation fails exactly when the source is impossible and the target possible. -/
namespace Talmud.PossibleFromTheImpossibleTithe
open Catalog

def paragraph4 : List String := ["אמר", "רבינא", "לאיתויי", "ולד", "המעושרת", "ולד", "המעושרת", "למה", "לי", "קרא", "עברה", "עברה", "מבכור", "קא", "גמר", "לה"]
def paragraph5 : List String := ["אצטריך", "ס\"ד", "אמינא", "אין", "דנין", "אפשר", "משאי", "אפשר", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev offspringExcluded (isOffspring ofTithe : Bool) : Bool := isOffspring && ofTithe
abbrev mayDerive (sourcePossible targetPossible : Bool) : Bool := sourcePossible || !targetPossible

theorem textualCase (o t : Bool) :
    ((words.drop 2).take 3 = ["לאיתויי", "ולד", "המעושרת"]) ∧
    (offspringExcluded o t = true ↔ o = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (s t : Bool) :
    ((words.drop 19).take 5 = ["אין", "דנין", "אפשר", "משאי", "אפשר"]) ∧
    (mayDerive s t = false ↔ s = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.PossibleFromTheImpossibleTithe
