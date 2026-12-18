import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63b:8. Take the hundred birds as belonging to a single kind, as the teaching says. The abbreviated numerals in the text are seven hundred kinds of fish and eight hundred kinds of locusts. -/
namespace Talmud.HundredEasternBirds
open Catalog

def words : List String := ["תניא", "איסי", "בן", "יהודה", "אומר", "מאה", "עופות", "טמאין", "יש", "במזרח", "וכולן", "מין", "איה", "הן", "תני", "אבימי", "בריה", "דר'", "אבהו", "ז'", "מאות", "מיני", "דגים", "הן", "וח'", "מאות", "מיני", "חגבים", "ולעופות", "אין", "מספר", "עופות", "כ\"ד", "הוו", "אלא", "ולעופות", "טהורים", "אין", "מספר"]

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 1).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «avimi-b-abbahu» then decide ((words.drop 15).take 1 = ["אבימי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 17).take 2 = ["דר'", "אבהו"]) else
  false

theorem textualCase (b k : Nat) :
    (participant «rabbi-abahu» = true) ∧
    ((inPassage «issi-b-yehudah» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 5).take 9 = ["מאה", "עופות", "טמאין", "יש", "במזרח", "וכולן", "מין", "איה", "הן"]) ∧
    (b = 100 → k = 1 → b - k = 99)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f g : Nat) :
    (participant «rabbi-abahu» = true) ∧
    ((inPassage «issi-b-yehudah» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 20).take 4 = ["מאות", "מיני", "דגים", "הן"] ∧
     (words.drop 25).take 3 = ["מאות", "מיני", "חגבים"]) ∧
    (f = 700 → g = 800 → g - f = 100 ∧ f + g = 1500)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HundredEasternBirds
