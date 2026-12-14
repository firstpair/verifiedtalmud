import VerifiedTalmud.Catalog
/-! 4b:9–10. If the second day rested on doubt alone, knowing the calendar would remove it. The day is kept, so on this argument the two days are one sanctity, as Rav Asi holds. Torches and later messengers carried the news; a place reached by neither was in doubt, which supports Rav. -/
namespace Talmud.TwoDaysWithFixedCalendar
open Catalog

def paragraph9 : List String := ["אמר", "ר'", "זירא", "כותיה", "דרב", "אסי", "מסתברא", "דהאידנא", "ידעינן", "בקביעא", "דירחא", "וקא", "עבדינן", "תרי", "יומי"]
def paragraph10 : List String := ["אמר", "אביי", "כותיה", "דרב", "מסתברא", "דתנן", "בראשונה", "היו", "משיאין", "משואות", "משקלקלו", "הכותים", "התקינו", "שיהו", "שלוחין", "יוצאין"]

def words : List String := paragraph9 ++ paragraph10
abbrev keptToday (calendarKnown oneSanctity : Bool) := !calendarKnown || oneSanctity
abbrev informed (torches messengers : Bool) := torches || messengers

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["זירא", "כותיה"]) else
  if p = «rav-assi» then decide ((words.drop 4).take 2 = ["דרב", "אסי"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["אמר", "אביי"]) else
  if p = «rav» then decide ((words.drop 17).take 3 = ["כותיה", "דרב", "מסתברא"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["דהאידנא", "ידעינן", "בקביעא", "דירחא", "וקא", "עבדינן", "תרי", "יומי"]) ∧
    (keptToday k s = false ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (t m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 4 = ["בראשונה", "היו", "משיאין", "משואות"] ∧
     (words.drop 27).take 4 = ["התקינו", "שיהו", "שלוחין", "יוצאין"]) ∧
    (informed t m = false ↔ t = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.TwoDaysWithFixedCalendar
