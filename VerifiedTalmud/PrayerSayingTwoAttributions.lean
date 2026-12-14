import VerifiedTalmud.Catalog
/-! 23a:8. The list keeps both alternatives in the order given. The first and last candidates differ, so the attribution stays open. -/
namespace Talmud.PrayerSayingTwoAttributions
open Catalog

def words : List String := ["רב", "אשי", "ואיתימא", "רב", "חנינא", "בר", "פפא", "אמר", "שמור", "נקביך", "בשעה", "שאתה", "עומד", "בתפלה", "לפני."]

abbrev attribution : List Person := [«rav-ashi», «rabbi-hanina-b-pappa»]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 4).take 3 = ["חנינא", "בר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 0).take 7 = ["רב", "אשי", "ואיתימא", "רב", "חנינא", "בר", "פפא"]) ∧
    («rav-ashi» ∈ attribution ∧ «rabbi-hanina-b-pappa» ∈ attribution ∧ attribution.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 8).take 7 = ["שמור", "נקביך", "בשעה", "שאתה", "עומד", "בתפלה", "לפני."]) ∧
    (attribution.head? ≠ attribution.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerSayingTwoAttributions
