import VerifiedTalmud.Catalog
/-! 11b:16–17. Count the formula reported in Shmuel’s name as one and the conclusion as a second. The same count with the addition included. -/
namespace Talmud.TorahBlessingParts
open Catalog

def paragraph16 : List String := ["מאי", "מברך", "א\"ר", "יהודה", "אמר", "שמואל", "אשר", "קדשנו", "במצותיו", "וצונו", "לעסוק", "בדברי", "תורה"]
def paragraph17 : List String := ["ור'", "יוחנן", "מסיים", "בה", "הכי", "הערב", "נא", "ה'", "אלהינו", "את", "דברי", "תורתך", "בפינו", "ובפיפיות", "עמך", "בית", "ישראל", "ונהיה", "אנחנו", "וצאצאינו", "וצאצאי", "עמך", "בית", "ישראל", "כלנו", "יודעי", "שמך", "ועוסקי", "תורתך", "ברוך", "אתה", "ה'", "המלמד", "תורה", "לעמו", "ישראל"]

def words : List String := paragraph16 ++ paragraph17
abbrev parts (withAddition : Bool) : Nat := if withAddition then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["אשר", "קדשנו", "במצותיו", "וצונו", "לעסוק", "בדברי", "תורה"]) ∧
    (parts a = 1 ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 4 = ["המלמד", "תורה", "לעמו", "ישראל"]) ∧
    (parts a = 2 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TorahBlessingParts
