import VerifiedTalmud.Catalog
/-! 38a:16–18. The flags mark that we follow Rav Pappa and that the drill is the large one. He holds that the mishna speaks of a large drill. The flags mark that we follow Rabbi Meir and that the drill is the small one of physicians. Rabbi Meir says the small one; the Rabbis say the large drill of the Chamber. -/
namespace Talmud.WhichDrillBeitShammaiMeant
open Catalog

def paragraph16 : List String := ["רב", "פפא", "אמר", "מקדח", "גדול", "שנינו"]
def paragraph17 : List String := ["מכלל", "דמקדח", "סתם", "זוטרא", "נמי", "מכסלע", "הניחא", "לרבי", "מאיר", "אלא", "לרבנן", "מאי", "איכא", "למימר"]
def paragraph18 : List String := ["דתנן", "באיזה", "מקדח", "אמרו", "בקטן", "של", "רופאים", "דברי", "רבי", "מאיר", "וחכ\"א", "בגדול", "של", "לשכה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev largeDrillReading (papaView largeDrill : Bool) : Bool := papaView && largeDrill
abbrev drillIsSmall (meirView smallPhysician : Bool) : Bool := if meirView then smallPhysician else !smallPhysician

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-meir» then decide ((words.drop 28).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["רב", "פפא", "אמר", "מקדח", "גדול", "שנינו"]) ∧
    (largeDrillReading p l = true ↔ p = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 6 = ["בקטן", "של", "רופאים", "דברי", "רבי", "מאיר"]) ∧
    (drillIsSmall m s = true ↔ (m = true ∧ s = true) ∨ (m = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.WhichDrillBeitShammaiMeant
