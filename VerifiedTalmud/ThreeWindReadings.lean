import VerifiedTalmud.Catalog
/-! 60a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeWindReadings
open Catalog

def words : List String := ["אמר", "אביי", "הכא", "במאי", "עסקינן", "כגון", "שליבה", "מצד", "אחד", "ולבתו", "הרוח", "מצד", "אחר", "רבא", "אמר", "כגון", "שליבה", "ברוח", "מצויה", "ולבתו", "הרוח", "ברוח", "שאינה", "מצויה", "ר'", "זירא", "אמר", "כגון", "דצמרה", "צמורי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «rava» then atWords ["רבא"] else
  if p = «rav-zera» then atWords ["זירא"] else
  []

theorem directions :
    witness «abaye» = [1] ∧
    witness «rava» = [13] ∧
    atWords ["מצד", "אחד"] = [7] ∧
    atWords ["מצד", "אחר"] = [11] ∧
    atWords ["ברוח", "מצויה"] = [17] ∧
    atWords ["ברוח", "שאינה", "מצויה"] = [21] := by decide

theorem three :
    witness «abaye» = [1] ∧
    witness «rava» = [13] ∧
    witness «rav-zera» = [25] ∧
    atWords ["כגון"] = [5, 15, 27] ∧
    atWords ["כגון", "דצמרה", "צמורי"] = [27] := by decide

end Talmud.ThreeWindReadings
