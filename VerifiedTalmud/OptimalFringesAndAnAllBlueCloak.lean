import VerifiedTalmud.Catalog
/-! 38b:2–4. Levels: 0 mitzva not fulfilled, 1 fulfilled but not in the choicest way, 2 fulfilled in the choicest way. The first flag marks a cloak made entirely of sky-blue wool, the second inserting the sky-blue strings first. In such a cloak the choicest way puts the sky-blue first, since the fringe should match the corner. -/
namespace Talmud.OptimalFringesAndAnAllBlueCloak
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "שחיסר", "מצוה", "ועשה", "מצוה", "ומאי", "חיסר", "מצוה", "דלא", "עבד", "מצוה", "מן", "המובחר"]
def paragraph3 : List String := ["התינח", "לבן", "דאינו", "מעכב", "את", "התכלת", "תכלת", "דאינה", "מעכבת", "את", "הלבן", "מאי", "היא"]
def paragraph4 : List String := ["אמר", "רמי", "בר", "חמא", "לא", "נצרכא", "אלא", "לטלית", "שכולה", "תכלת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev quality (fulfilled optimal : Bool) : Nat := if !fulfilled then 0 else if optimal then 2 else 1
abbrev optimalOrder (allBlue blueFirst : Bool) : Bool := !allBlue || blueFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "שחיסר"]) else
  if p = «rami-b-hama» then decide ((words.drop 31).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 10).take 7 = ["חיסר", "מצוה", "דלא", "עבד", "מצוה", "מן", "המובחר"]) ∧
    (quality true false = 1 ∧ quality true true = 2 ∧ quality false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 34).take 6 = ["לא", "נצרכא", "אלא", "לטלית", "שכולה", "תכלת"]) ∧
    (optimalOrder true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OptimalFringesAndAnAllBlueCloak
