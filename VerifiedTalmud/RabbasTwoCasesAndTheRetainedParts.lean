import VerifiedTalmud.Catalog
/-! 70a:1–3. Use the aligned wall and sale cases. Prospective status is stringent for emergence through the wall and lenient for the intervening sale. A rule always choosing stringency agrees only in the first case. Assume retroactivity. Keeping the earlier parts until the majority emerges permits the objection, whereas immediate disposal removes its premise. -/
namespace Talmud.RabbasTwoCasesAndTheRetainedParts
open Catalog

def paragraph1 : List String := ["ואי", "אתמר", "בהא", "בהא", "קאמר", "רבה", "אבל", "בהא", "אימא", "מודי", "ליה", "לרב", "הונא", "צריכא"]
def paragraph2 : List String := ["תנן", "המבכרת", "המקשה", "לילד", "מחתך", "אבר", "אבר", "ומשליך", "לכלבים", "מאי", "לאו", "מחתך", "ומניח", "ואי", "אמרת", "למפרע", "הוא", "קדוש", "יקבר", "מיבעי", "ליה"]
def paragraph3 : List String := ["לא", "הכא", "במאי", "עסקינן", "במחתך", "ומשליך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev teachers := [«rabbah-b-nachmani»,«rav-huna»]
abbrev disputedStatus (prospective wallCase : Bool) := prospective == wallCase
abbrev earlierParts (retro retained majority : Bool) := retro && retained && majority

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 1 = ["רבה"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 3).take 11 = ["בהא", "קאמר", "רבה", "אבל", "בהא", "אימא", "מודי", "ליה", "לרב", "הונא", "צריכא"]) ∧
    (teachers.Nodup ∧ (disputedStatus true w = true ↔ w = true) ∧ disputedStatus false w ≠ disputedStatus true w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 23).take 4 = ["מאי", "לאו", "מחתך", "ומניח"] ∧
     (words.drop 27).take 5 = ["ואי", "אמרת", "למפרע", "הוא", "קדוש"] ∧
     (words.drop 35).take 6 = ["לא", "הכא", "במאי", "עסקינן", "במחתך", "ומשליך"]) ∧
    (earlierParts true true m ≠ earlierParts true false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbasTwoCasesAndTheRetainedParts
