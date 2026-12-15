import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:8–9. The first flag says the naziriteship is a long one, the second that days of leprosy fell within it. Only in a long naziriteship are those days also deducted. The first flag says the naziriteship is a short one, the second that the leprosy days were deducted. In a short naziriteship the hair must grow, which happens only if the days are not lost; Rav Sherevya asks how the mishna’s “he starts counting immediately” fits that case. -/
namespace Talmud.LongNaziriteshipDeductsLeprosyDays
open Catalog

def paragraph8 : List String := ["ומתחיל", "ומונה:", "אמר", "רב", "חסדא", "ל\"ש", "אלא", "בנזירות", "מועטת", "אבל", "בנזירות", "מרובה", "מיסלק", "נמי", "סלקין", "ליה"]
def paragraph9 : List String := ["מתיב", "רב", "שרביא", "מתחיל", "ומונה", "מיד", "ואין", "מבטל", "בהן", "את", "הקודמין", "במאי", "אילימא", "בנזירות", "מועטת", "קבעי", "גידול", "שיער"]

def words : List String := paragraph8 ++ paragraph9
abbrev daysDeducted (longVow impureDays : Bool) : Bool := longVow && impureDays
abbrev hairStillGrows (shortVow deducted : Bool) : Bool := shortVow && !deducted

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-sherevya» then decide ((words.drop 16).take 3 = ["מתיב", "רב", "שרביא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 9).take 7 = ["אבל", "בנזירות", "מרובה", "מיסלק", "נמי", "סלקין", "ליה"]) ∧
    (daysDeducted true true = true ∧ daysDeducted false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 31).take 3 = ["קבעי", "גידול", "שיער"]) ∧
    (hairStillGrows true false = true ∧ hairStillGrows s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LongNaziriteshipDeductsLeprosyDays
