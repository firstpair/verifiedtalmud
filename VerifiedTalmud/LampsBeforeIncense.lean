import VerifiedTalmud.Catalog
/-! 14b:9. The first flag takes Abba Shaul’s view, the second reads “when he cleans the lamps, he shall burn it” as giving the order. The Rabbis, whose order the mishna follows, put the incense first whatever the reading of the verse. -/
namespace Talmud.LampsBeforeIncense
open Catalog

def words : List String := ["מאי", "טעמא", "דאבא", "שאול", "דכתיב", "(שמות", "ל,", "ז)", "בבקר", "בבקר", "בהיטיבו", "את", "הנרות", "והדר", "יקטירנה", "ורבנן", "מאי", "קאמר", "רחמנא"]

abbrev incenseAfterLamps (abbaShaulView readsInOrder : Bool) := abbaShaulView && readsInOrder

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 2).take 2 = ["דאבא", "שאול"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 10).take 5 = ["בהיטיבו", "את", "הנרות", "והדר", "יקטירנה"]) ∧
    (incenseAfterLamps true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 15).take 4 = ["ורבנן", "מאי", "קאמר", "רחמנא"]) ∧
    (incenseAfterLamps false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LampsBeforeIncense
