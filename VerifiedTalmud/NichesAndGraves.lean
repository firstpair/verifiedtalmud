import VerifiedTalmud.Catalog
/-! 8b:2–3. The flag records fresh digging as opposed to adjusting an existing niche. The flag records that the place is made by digging. A grave is made by building. -/
namespace Talmud.NichesAndGraves
open Catalog

def paragraph2 : List String := ["מתני׳", "אין", "חופרין", "כוכין", "וקברות", "במועד", "אבל", "מחנכין", "את", "הכוכין", "במועד", "ועושין", "נברכת", "במועד", "וארון", "עם", "המת", "בחצר", "רבי", "יהודה", "אוסר", "אלא", "אם", "כן", "יש", "עמו", "נסרים:"]
def paragraph3 : List String := ["גמ׳", "מאי", "כוכין", "ומאי", "קברות", "אמר", "רב", "יהודה", "כוכין", "בחפירה", "וקברות", "בבנין", "תניא", "נמי", "הכי", "אלו", "הן", "כוכין", "ואלו", "הן", "קברות", "כוכין", "בחפירה", "וקברות", "בבנין:"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (dig : Bool) := !dig
abbrev niche (dug : Bool) := dug

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["רבי", "יהודה", "אוסר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 10 = ["אין", "חופרין", "כוכין", "וקברות", "במועד", "אבל", "מחנכין", "את", "הכוכין", "במועד"]) ∧
    (allowed d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 35).take 4 = ["כוכין", "בחפירה", "וקברות", "בבנין"]) ∧
    (niche a ≠ niche b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NichesAndGraves
