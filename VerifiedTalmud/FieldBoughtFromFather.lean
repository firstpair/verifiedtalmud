import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26b:14–15. A true flag means the father died before the consecration. A true value means the field is treated as an ancestral field. His reading turns on the field being fit to become ancestral, whatever the order of events. -/
namespace Talmud.FieldBoughtFromFather
open Catalog

def paragraph14 : List String := ["מתני׳", "הלוקח", "שדה", "מאביו", "ומת", "אביו", "ואח\"כ", "הקדישה", "הרי", "היא", "כשדה", "אחוזה", "הקדישה", "ואח\"כ", "מת", "אביו", "הרי", "היא", "כשדה", "מקנה", "דברי", "ר\"מ"]
def paragraph15 : List String := ["רבי", "יהודה", "ור\"ש", "אומרים", "הרי", "היא", "כשדה", "אחוזה", "שנאמר", "(ויקרא", "כז,", "טז)", "אם", "משדה", "מקנתו", "אשר", "לא", "משדה", "אחוזתו", "שדה", "שאינה", "ראויה", "להיות", "שדה", "אחוזה", "יצתה", "זו", "שהיא", "ראויה", "להיות", "שדה", "אחוזה"]

def words : List String := paragraph14 ++ paragraph15
abbrev firstView (fatherDiedFirst : Bool) := fatherDiedFirst
abbrev yehudaView (_fatherDiedFirst : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph14.drop 20).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase (d : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["הרי", "היא", "כשדה", "מקנה", "דברי"]) ∧
    (firstView d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 13 = ["שדה", "שאינה", "ראויה", "להיות", "שדה", "אחוזה", "יצתה", "זו", "שהיא", "ראויה", "להיות", "שדה", "אחוזה"]) ∧
    (firstView d ≠ yehudaView d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FieldBoughtFromFather
