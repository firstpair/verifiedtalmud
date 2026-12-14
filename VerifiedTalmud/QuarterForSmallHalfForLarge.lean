import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:6–7. The value of eight is an illustration. A quarter is paid for a small animal and a half for a large one; Rav Pappa explains that the loss differs. Rav Huna bar Manoaḥ answers in the name of Rav Aḥa bar Ika, who is not linked: the Sages touched on the decree against those who raise small animals. -/
namespace Talmud.QuarterForSmallHalfForLarge
open Catalog

def paragraph6 : List String := ["תנא", "כשהוא", "משלם", "משלם", "רביע", "לדקה", "ומחצה", "לגסה", "מאי", "טעמא", "אמר", "רב", "פפא", "זה", "הפסד", "מרובה", "וזה", "הפסד", "מועט"]
def paragraph7 : List String := ["אי", "הכי", "לפום", "פסידא", "לישלם", "אמר", "רב", "הונא", "בר", "מנוח", "משמיה", "דרב", "אחא", "בר", "איקא", "משום", "גזירת", "מגדלי", "בהמה", "דקה", "נגעו", "בה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev paysLess (smallAnimal decreeOnRaisers : Bool) := smallAnimal && decreeOnRaisers

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-huna-b-manoah» then decide ((words.drop 26).take 3 = ["הונא", "בר", "מנוח"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 3).take 5 = ["משלם", "רביע", "לדקה", "ומחצה", "לגסה"]) ∧
    (v = 8 → v / 4 = 2 ∧ v / 2 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 34).take 6 = ["משום", "גזירת", "מגדלי", "בהמה", "דקה", "נגעו"]) ∧
    (paysLess s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.QuarterForSmallHalfForLarge
