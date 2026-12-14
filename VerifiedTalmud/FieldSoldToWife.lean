import VerifiedTalmud.Catalog
/-! 51a:10–12. A true flag marks a loan taken from his own slave or wife. The teaching says they have no claim on him. A true flag would mark the sale as a ruse to uncover hidden money. The ruling does not treat it so, and she acquires. -/
namespace Talmud.FieldSoldToWife
open Catalog

def paragraph10 : List String := ["מיתיבי", "לוה", "מן", "העבד", "ושחררו", "מן", "האשה", "וגרשה", "אין", "להן", "עליו", "כלום", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "לגלויי", "זוזי", "הוא", "דבעי"]
def paragraph11 : List String := ["שאני", "התם", "דלא", "ניחא", "ליה", "לשווייה", "נפשיה", "(משלי", "כב,", "ז)", "עבד", "לוה", "לאיש", "מלוה"]
def paragraph12 : List String := ["שלח", "רב", "הונא", "בר", "אבין", "המוכר", "שדה", "לאשתו", "קנתה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev owes (lenderWasSlaveOrWife : Bool) := !lenderWasSlaveOrWife
abbrev wifeAcquires (suspectedRuse : Bool) := !suspectedRuse

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-avin» then decide ((words.drop 37).take 3 = ["הונא", "בר", "אבין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna-b-avin» = true ∧
     (words.drop 8).take 4 = ["אין", "להן", "עליו", "כלום"]) ∧
    (owes d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna-b-avin» = true ∧
     (words.drop 40).take 4 = ["המוכר", "שדה", "לאשתו", "קנתה"]) ∧
    (wifeAcquires s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FieldSoldToWife
