import VerifiedTalmud.Catalog
/-! 30b:2–3. Day 41 begins a fresh seven-day impurity, so the count is spoiled until day 48, as the Hebrew says. The same seven days after day 81 run to day 88; she is clean only after that. -/
namespace Talmud.SpoiledUntilTheFortyEighth
open Catalog

def paragraph2 : List String := ["שאם", "תראה", "יום", "ל\"ד", "ותחזור", "ותראה", "יום", "מ'", "ואחד", "תהא", "מקולקלת", "עד", "מ\"ח"]
def paragraph3 : List String := ["וכן", "לענין", "נקבה", "שאם", "תראה", "יום", "ע\"ד", "ותחזור", "ותראה", "יום", "פ\"א", "תהא", "מקולקלת", "עד", "פ\"ח"]

def words : List String := paragraph2 ++ paragraph3
abbrev spoiledUntil (secondSighting : Nat) : Nat := secondSighting + 7
abbrev cleanAfter (secondSighting day : Nat) : Bool := decide (spoiledUntil secondSighting < day)

theorem textualCase (d : Nat) :
    ((words.drop 1).take 12 = ["תראה", "יום", "ל\"ד", "ותחזור", "ותראה", "יום", "מ'", "ואחד", "תהא", "מקולקלת", "עד", "מ\"ח"]) ∧
    (spoiledUntil 41 = 48 ∧ (spoiledUntil d = 48 → d = 41)) := by
  refine ⟨by decide, ?_⟩
  unfold spoiledUntil
  omega

theorem consequence  :
    ((words.drop 17).take 11 = ["תראה", "יום", "ע\"ד", "ותחזור", "ותראה", "יום", "פ\"א", "תהא", "מקולקלת", "עד", "פ\"ח"]) ∧
    (spoiledUntil 81 = 88 ∧ cleanAfter 81 88 = false ∧ cleanAfter 81 89 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpoiledUntilTheFortyEighth
