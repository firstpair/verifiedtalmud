import VerifiedTalmud.Catalog
/-! 45b:9. A true flag means holding that the lamp is set aside. He did not move it. Record only the relation stated. Abaye infers that Rabbi Yoḥanan agrees with Rabbi Yehuda about set-aside objects. The host, Rabbi Abba of Haifa, has no catalog entry. -/
namespace Talmud.LampOnTheCloak
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "ואת", "לא", "תסברא", "דר'", "יוחנן", "כר'", "יהודה", "הא", "ר'", "אבא", "ורבי", "אסי", "איקלעו", "לבי", "ר'", "אבא", "דמן", "חיפא", "ונפל", "מנרתא", "על", "גלימיה", "דר'", "אסי", "ולא", "טילטלה", "מאי", "טעמא", "לאו", "משום", "דרבי", "אסי", "תלמידיה", "דר'", "יוחנן", "הוה", "ור'", "יוחנן", "כרבי", "יהודה", "ס\"ל", "דאית", "ליה", "מוקצה"]

abbrev moves (holdsMuktze : Bool) := !holdsMuktze
abbrev teacher (p : Person) : Option Person := if p = «rabbi-assi» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «rabbi-abba» then decide ((words.drop 13).take 2 = ["אבא", "ורבי"]) else
  if p = «rabbi-assi» then decide ((words.drop 15).take 1 = ["אסי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 22).take 8 = ["ונפל", "מנרתא", "על", "גלימיה", "דר'", "אסי", "ולא", "טילטלה"]) ∧
    (moves h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 34).take 6 = ["דרבי", "אסי", "תלמידיה", "דר'", "יוחנן", "הוה"]) ∧
    (teacher «rabbi-assi» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LampOnTheCloak
