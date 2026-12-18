import VerifiedTalmud.Catalog
/-! 11a:5–7. Number the funds: 0 undesignated, 1 sin offering, 2 burnt offering, 3 peace offering. Only the burnt offering money. -/
namespace Talmud.NaziriteMoneyAfterDeath
open Catalog

def paragraph5 : List String := ["מתני׳", "המפריש", "מעות", "לנזירותו", "לא", "נהנין", "ולא", "מועלין", "מפני", "שהן", "ראוין", "לבא", "כולן", "שלמים"]
def paragraph6 : List String := ["מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה", "מעות", "מפורשים", "דמי", "חטאת", "ילכו", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין"]
def paragraph7 : List String := ["דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן", "דמי", "שלמים", "יביאו", "שלמים", "ונאכלין", "ליום", "אחד", "ואין", "טעונין", "לחם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fate2231 (kind : Nat) : String := if kind = 0 then "gift" else if kind = 1 then "deadSea" else if kind = 2 then "burnt" else "peace"
abbrev misuse2231 (kind : Nat) : Bool := kind == 2

theorem textualCase  :
    ((words.drop 14).take 14 = ["מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה", "מעות", "מפורשים", "דמי", "חטאת", "ילכו", "לים", "המלח"]) ∧
    (fate2231 0 = "gift" ∧ fate2231 1 = "deadSea" ∧ fate2231 3 = "peace") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן"]) ∧
    (misuse2231 2 = true ∧ misuse2231 1 = false ∧ misuse2231 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteMoneyAfterDeath
