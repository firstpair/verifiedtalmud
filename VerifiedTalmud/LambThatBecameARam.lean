import VerifiedTalmud.Catalog
/-! 65b:12–13. The first flag marks the change in the animal, the second Rabbi Ile’a’s view that the change acquires it for the thief, who then slaughters and sells his own. Rabbi Ile’a is left unnamed because the catalog entry for that name is the Tanna. The thief pays double and fourfold or fivefold according to the value when stolen, so the change did not acquire the animal for him. Fivefold applies to an ox and fourfold to a sheep; values are per unit. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.LambThatBecameARam
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "אילעא", "גנב", "טלה", "ונעשה", "איל", "עגל", "ונעשה", "שור", "נעשה", "שינוי", "בידו", "וקנאו", "טבח", "ומכר", "שלו", "הוא", "טובח", "שלו", "הוא", "מוכר"]
def paragraph13 : List String := ["איתיביה", "רבי", "חנינא", "לר'", "אילעא", "גנב", "טלה", "ונעשה", "איל", "עגל", "ונעשה", "שור", "משלם", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "כעין", "שגנב", "ואי", "ס\"ד", "קנייה", "בשינוי", "אמאי", "משלם", "שלו", "הוא", "טובח", "שלו", "הוא", "מוכר"]

def words : List String := paragraph12 ++ paragraph13
abbrev ownsAfterChange (changed changeAcquires : Bool) := changed && changeAcquires
abbrev paysFourOrFive (changed changeAcquires : Bool) := !ownsAfterChange changed changeAcquires
abbrev penalty (isOx : Bool) (value : Nat) : Nat := if isOx then 5 * value else 4 * value

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 23).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 10).take 4 = ["נעשה", "שינוי", "בידו", "וקנאו"] ∧
     (words.drop 16).take 6 = ["שלו", "הוא", "טובח", "שלו", "הוא", "מוכר"]) ∧
    (paysFourOrFive true true = false ∧ paysFourOrFive false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 34).take 8 = ["משלם", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "כעין", "שגנב"]) ∧
    (paysFourOrFive true false = true ∧ penalty true 1 = 5 ∧ penalty false 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LambThatBecameARam
