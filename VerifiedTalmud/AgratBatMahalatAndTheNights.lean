import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 112b:15. On those nights Agrat bat Maḥalat goes out with her hosts of destroying angels. The flags mark the night before Wednesday and the night before Shabbat; on any other night the baraita’s warning does not apply. A ribbo is ten thousand; eighteen ribbo are 180,000, as the English gives. -/
namespace Talmud.AgratBatMahalatAndTheNights
open Catalog

def words : List String := ["אל", "תצא", "יחידי", "בלילה", "דתניא", "לא", "יצא", "יחידי", "בלילה", "לא", "בלילי", "רביעיות", "ולא", "בלילי", "שבתות", "מפני", "שאגרת", "בת", "מחלת", "היא", "ושמונה", "עשרה", "רבוא", "של", "מלאכי", "חבלה", "יוצאין", "וכל", "אחד", "ואחד", "יש", "לו", "רשות", "לחבל", "בפני", "עצמו"]

abbrev dangerousNight (eveOfWednesday eveOfShabbat : Bool) : Bool := eveOfWednesday || eveOfShabbat
abbrev goesOut : Person := «agrat-bat-mahalat»
abbrev hosts (ribbo count : Nat) : Nat := ribbo * count

def inPassage (p : Person) : Bool :=
  if p = «agrat-bat-mahalat» then decide ((words.drop 16).take 3 = ["שאגרת", "בת", "מחלת"]) else
  false

theorem textualCase  :
    (inPassage «agrat-bat-mahalat» = true ∧
     (words.drop 15).take 5 = ["מפני", "שאגרת", "בת", "מחלת", "היא"]) ∧
    (goesOut = «agrat-bat-mahalat» ∧ dangerousNight true false = true ∧ dangerousNight false true = true ∧ dangerousNight false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Nat) :
    (inPassage «agrat-bat-mahalat» = true ∧
     (words.drop 20).take 6 = ["ושמונה", "עשרה", "רבוא", "של", "מלאכי", "חבלה"]) ∧
    (r = 10000 → hosts r 18 = 180000) := by
  refine ⟨by decide, ?_⟩
  unfold hosts
  omega

end Talmud.AgratBatMahalatAndTheNights
