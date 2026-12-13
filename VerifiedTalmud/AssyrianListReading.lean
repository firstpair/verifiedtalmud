import VerifiedTalmud.Catalog
/-! 94a:12. The passage groups royal names under Sennacherib. Count literary designations only. The historical identities of the kings are outside this model. -/
namespace Talmud.AssyrianListReading
open Catalog

def words : List String := ["סנחריב", "דכתיב", "ביה", "(מלכים", "ב", "טו,", "כט)", "תגלת", "פלאסר", "(דברי", "הימים", "ב", "כח,", "כ)", "פלנאסר", "(מלכים", "ב", "יז,", "ג)", "שלמנאסר", "(מלכים", "ב", "טו,", "יט)", "פול", "(ישעיהו", "כ,", "א)", "סרגון", "(סרגין)", "(עזרא", "ד,", "י)", "אסנפר", "רבא", "ויקירא", "והאיכא", "סנחריב", "שסיחתו", "ריב", "דבר", "אחר", "שסח", "וניחר", "דברים", "כלפי", "מעלה"]

def units (splitFinal : Bool) := 5 + (if splitFinal then 3 else 1 : Nat)
def count (splitFinal includeEpithet : Bool) := units splitFinal + (if includeEpithet then 1 else 0 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «sennacherib» then decide ((words.drop 0).take 2 = ["סנחריב", "דכתיב"]) else
  if p = «tiglat-pileser-(iii)» then decide ((words.drop 7).take 2 = ["תגלת", "פלאסר"]) else
  false

theorem parse (s e : Bool) :
    (inPassage «sennacherib» = true ∧
     inPassage «tiglat-pileser-(iii)» = true ∧
     (words.drop 7).take 2 = ["תגלת", "פלאסר"] ∧
     (words.drop 33).take 3 = ["אסנפר", "רבא", "ויקירא"] ∧
     (words.drop 36).take 2 = ["והאיכא", "סנחריב"]) ∧
    (count s e = 8 ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem epithet (s : Bool) :
    (inPassage «sennacherib» = true ∧
     inPassage «tiglat-pileser-(iii)» = true ∧
     (words.drop 38).take 2 = ["שסיחתו", "ריב"] ∧
     (words.drop 40).take 4 = ["דבר", "אחר", "שסח", "וניחר"]) ∧
    (count s true = count s false + 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AssyrianListReading
