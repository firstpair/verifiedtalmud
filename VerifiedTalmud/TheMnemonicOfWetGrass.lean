import VerifiedTalmud.Catalog
/-! 69b:8–9. This historical passage associates the wet form with binding and the dry form with loosening. The model records terminology only. The mnemonic uses wet grass blocking a stream to distinguish the two labels. -/
namespace Talmud.TheMnemonicOfWetGrass
open Catalog

def paragraph8 : List String := ["לכירצא", "אנפקא", "דחמרא", "באטרפא", "דעראה", "לכירצא", "חיורא", "ליתי", "ביזרא", "גלגילא", "וניציירה", "בשיסתג", "וניתייריה", "במיא", "ונשתיה", "ונזדהר", "מבינתא", "דאי", "לא", "מנקבא", "לה", "למעייניה"]
def paragraph9 : List String := ["למיסר", "סיסין", "רטיבא", "במיא", "למישרא", "יבישתא", "במיא", "וסימנך", "איצא", "רטיבא", "דסכר", "נהרא"]

def words : List String := paragraph8 ++ paragraph9
abbrev label273 (wet : Bool) := if wet then "binding" else "loosening"

theorem textualCase  :
    ((words.drop 22).take 7 = ["למיסר", "סיסין", "רטיבא", "במיא", "למישרא", "יבישתא", "במיא"]) ∧
    (label273 true = "binding" ∧ label273 false = "loosening") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 29).take 5 = ["וסימנך", "איצא", "רטיבא", "דסכר", "נהרא"]) ∧
    (label273 w = "binding" ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheMnemonicOfWetGrass
