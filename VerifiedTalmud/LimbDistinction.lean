import VerifiedTalmud.Catalog
/-! 43b:6. Two cases concerning a priest’s father in this attribution. -/
namespace Talmud.LimbDistinction
open Catalog

def words : List String := ["לא", "ההיא", "ר'", "יהודה", "היא", "דתניא", "רבי", "יהודה", "אומר", "לה", "מיטמא", "ואינו", "מיטמא", "לאברי'", "שאינו", "מיטמא", "על", "אבר", "מן", "החי", "של", "אביו", "אבל", "מיטמא", "הוא", "לאבר", "מן", "המת", "של", "אביו"]

def relation (p : Person) (living : Bool) := if p = «rabbi-yehudah-b-ilai» then words[if living then 19 else 27]? else none
theorem comparison : relation «rabbi-yehudah-b-ilai» true = some "החי" ∧ relation «rabbi-yehudah-b-ilai» false = some "המת" ∧
    (words.drop 20).take 2 = words.drop 28 := by decide
theorem ruler (l : Bool) : relation «rabbi-yehudah-b-ilai» l = some "המת" ↔ l = false := by cases l <;> decide

end Talmud.LimbDistinction
