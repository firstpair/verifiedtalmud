import VerifiedTalmud.Catalog
/-! 48a:5. There the perforation is attributed to the wall, which seals it, and the animal is kosher. The first flag is attachment to the chest wall; the second that two lobes are stuck together. If this lobe is perforated it is a tereifa and if that one is perforated it is a tereifa, so there is nothing to attribute the hole to. -/
namespace Talmud.LobesStuckTogetherAndTheChestWall
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אשי", "האי", "מאי", "בשלמא", "הכא", "תלינן", "בדופן", "וכשרה", "אבל", "התם", "אי", "האי", "נקיב", "טרפה", "ואי", "האי", "נקיב", "טרפה"]

abbrev permitted (wallSide lobesStuck : Bool) : Bool := wallSide && !lobesStuck

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["הכא", "תלינן", "בדופן", "וכשרה"]) ∧
    (permitted true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 4 = ["ואי", "האי", "נקיב", "טרפה"]) ∧
    (permitted w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LobesStuckTogetherAndTheChestWall
