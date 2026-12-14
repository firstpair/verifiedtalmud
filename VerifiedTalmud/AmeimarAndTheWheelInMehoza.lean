import VerifiedTalmud.Catalog
/-! 104a:24–25. The flags mark the Temple and gardens or ruins nearby. Outside the Temple the Sages decreed lest he water his garden; in the Temple there is no decree. Ameimar reasoned that Meḥoza has neither gardens nor ruins, so the decree’s reason is absent. The next paragraph reports that he later saw a problem; the model records only his first ruling. -/
namespace Talmud.AmeimarAndTheWheelInMehoza
open Catalog

def paragraph24 : List String := ["לא", "גזירה", "שמא", "ימלא", "לגינתו", "ולחורבתו"]
def paragraph25 : List String := ["אמימר", "שרא", "למימלא", "בגילגלא", "במחוזא", "אמר", "מאי", "טעמא", "גזרו", "רבנן", "שמא", "ימלא", "לגינתו", "ולחורבתו", "הכא", "לא", "גינה", "איכא", "ולא", "חורבה", "איכא"]

def words : List String := paragraph24 ++ paragraph25
abbrev mayDrawByWheel (inTemple gardensNearby : Bool) := inTemple || !gardensNearby

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 6).take 1 = ["אמימר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 1).take 5 = ["גזירה", "שמא", "ימלא", "לגינתו", "ולחורבתו"]) ∧
    (mayDrawByWheel false true = false ∧ mayDrawByWheel true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     (words.drop 20).take 7 = ["הכא", "לא", "גינה", "איכא", "ולא", "חורבה", "איכא"]) ∧
    (mayDrawByWheel false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmeimarAndTheWheelInMehoza
