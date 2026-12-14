import VerifiedTalmud.Catalog
/-! 19a:12–13. The flags record that freedom is a benefit to the slave and Abaye’s rule that the witnesses acquire for him by their signatures. The flags record that he brings proof of the date he received the bill and that he received it before the sale. -/
namespace Talmud.WitnessesAcquireForTheSlave
open Catalog

def paragraph12 : List String := ["הניחא", "למ\"ד", "זכות", "הוא", "לעבד", "שיוצא", "מתחת", "רבו", "לחירות", "וכאביי", "דאמר", "עדיו", "בחתומיו", "זכין", "ליה", "שפיר", "אלא", "למ\"ד", "חוב", "הוא", "לעבד", "שיוצא", "מתחת", "יד", "רבו", "לחירות", "מאי", "איכא", "למימר"]
def paragraph13 : List String := ["דכי", "אתי", "למטרף", "אמרינן", "ליה", "אייתי", "ראיה", "אימת", "מטא", "שחרור", "לידך:"]

def words : List String := paragraph12 ++ paragraph13
abbrev acquiredAtSigning (benefit abayeRule : Bool) := benefit && abayeRule
abbrev collects (bringsProof possessedBeforeSale : Bool) := bringsProof && possessedBeforeSale

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 3 = ["וכאביי", "דאמר", "עדיו"]) else
  false

theorem textualCase (b a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["וכאביי", "דאמר", "עדיו", "בחתומיו", "זכין", "ליה"]) ∧
    (acquiredAtSigning b a = true ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (p s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 5 = ["אייתי", "ראיה", "אימת", "מטא", "שחרור"]) ∧
    (collects p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.WitnessesAcquireForTheSlave
