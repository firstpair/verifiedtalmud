import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22b:10–12. The first flag marks that the visitor finds the woman. The second, from the alternative answer, marks a preference for the animal. The alternative answer assumes the preference. -/
namespace Talmud.IsolatedAnimalSuspicion
open Catalog

def paragraph10 : List String := ["נקבות", "אצל", "נקבות", "מאי", "טעמא", "לא", "מייחדינן", "אמר", "מר", "עוקבא", "בר", "חמא", "מפני", "שהעובדי", "כוכבים", "מצויין", "אצל", "נשי", "חבריהן", "ופעמים", "שאינו", "מוצאה", "ומוצא", "את", "הבהמה", "ורובעה"]
def paragraph11 : List String := ["ואיבעית", "אימא", "אפילו", "מוצאה", "נמי", "רובעה", "דאמר", "מר", "חביבה", "עליהן", "בהמתן", "של", "ישראל", "יותר", "מנשותיהן", "דא\"ר", "יוחנן", "בשעה", "שבא", "נחש", "על", "חוה", "הטיל", "בה", "זוהמא", "אי", "הכי", "ישראל", "נמי", "ישראל", "שעמדו", "על", "הר", "סיני", "פסקה", "זוהמתן", "עובדי", "כוכבים", "שלא", "עמדו", "על", "הר", "סיני", "לא", "פסקה", "זוהמתן"]
def paragraph12 : List String := ["איבעיא", "להו", "עופות", "מאי", "תא", "שמע", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "חנינא", "אני", "ראיתי", "עובד", "כוכבים", "שלקח", "אווז", "מן", "השוק", "רבעה", "חנקה", "צלאה", "ואכלה", "וא\"ר", "ירמיה", "מדיפתי", "אני", "ראיתי", "ערבי", "אחד", "שלקח", "ירך", "מן", "השוק", "וחקק", "בה", "כדי", "רביעה", "רבעה", "צלאה", "ואכלה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev risk (wifeFound prefersAnimal : Bool) := !wifeFound || prefersAnimal

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((words.drop 9).take 3 = ["עוקבא", "בר", "חמא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 79).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 82).take 1 = ["שמואל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 85).take 1 = ["חנינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 19).take 6 = ["ופעמים", "שאינו", "מוצאה", "ומוצא", "את", "הבהמה"]) ∧
    (risk w false = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 28).take 4 = ["אפילו", "מוצאה", "נמי", "רובעה"]) ∧
    (risk w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IsolatedAnimalSuspicion
