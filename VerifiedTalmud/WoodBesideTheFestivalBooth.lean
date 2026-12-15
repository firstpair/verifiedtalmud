import VerifiedTalmud.Catalog
/-! 30b:4. In the teaching presented before Rabbi Yoḥanan, distinguish loose adjacent wood from the booth itself. Model the initial dispute before subsequent qualifications. Assume no stipulation and restrict the question to the booth itself. -/
namespace Talmud.WoodBesideTheFestivalBooth
open Catalog

def words : List String := ["תניא", "ר'", "חייא", "בר", "יוסף", "קמיה", "דר'", "יוחנן", "אין", "נוטלין", "עצים", "מן", "הסוכה", "אלא", "מן", "הסמוך", "לה", "ור'", "שמעון", "מתיר", "ושוין", "בסוכת", "החג", "בחג", "שאסורה", "ואם", "התנה", "עליה", "הכל", "לפי", "תנאו"]

abbrev takeWood (lenient adjacent festival : Bool) := adjacent || (lenient && !festival)

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 1).take 4 = ["ר'", "חייא", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["דר'", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 9 = ["אין", "נוטלין", "עצים", "מן", "הסוכה", "אלא", "מן", "הסמוך", "לה"] ∧
     (words.drop 17).take 3 = ["ור'", "שמעון", "מתיר"]) ∧
    (takeWood true a false ≠ takeWood false a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 5 = ["ושוין", "בסוכת", "החג", "בחג", "שאסורה"]) ∧
    (takeWood l false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WoodBesideTheFestivalBooth
