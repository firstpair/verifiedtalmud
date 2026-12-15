import VerifiedTalmud.Catalog
/-! 24b:7. After death the unallocated sum goes to communal gifts. Money specified for a sin offering goes to the Dead Sea. The list then gives the two other specified uses. Burnt and peace offerings retain their designations. The separate misuse test compares burnt-offering money with sin-offering money only. Absence of misuse liability does not permit benefit. -/
namespace Talmud.NaziriteFundsAfterTheDonorsDeath
open Catalog

def words : List String := ["מת", "והיו", "לו", "מעות", "סתומים", "יפלו", "לנדבה", "מעות", "מפורשין", "דמי", "חטאת", "יוליך", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין", "דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן", "דמי", "שלמים", "יביאו", "שלמים", "ונאכלין", "ליום", "אחד", "ואינן", "טעונין", "לחם"]

abbrev destinations := ["communal gifts","Dead Sea","burnt offering","peace offering"]
abbrev misuse (burnt : Bool) := burnt

theorem textualCase  :
    ((words.drop 3).take 4 = ["מעות", "סתומים", "יפלו", "לנדבה"] ∧
     (words.drop 9).take 5 = ["דמי", "חטאת", "יוליך", "לים", "המלח"]) ∧
    (destinations.take 2 = ["communal gifts","Dead Sea"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["לא", "נהנין", "ולא", "מועלין"] ∧
     (words.drop 18).take 6 = ["דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן"] ∧
     (words.drop 24).take 4 = ["דמי", "שלמים", "יביאו", "שלמים"]) ∧
    (destinations.drop 2 = ["burnt offering","peace offering"] ∧ misuse true = true ∧ misuse false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteFundsAfterTheDonorsDeath
