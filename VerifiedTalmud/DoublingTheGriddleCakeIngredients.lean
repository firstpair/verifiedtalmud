import VerifiedTalmud.Catalog
/-! 52b:1–2. Under the Rabbis use one handful as the base. Leave the extension of doubling open. Use three log as the base in the aligned edition. Neither outcome is decided here. -/
namespace Talmud.DoublingTheGriddleCakeIngredients
open Catalog

def paragraph1 : List String := ["לרבנן", "הוכפלה", "לבונתו", "או", "לא", "מי", "אמרינן", "מתוך", "שהוכפלה", "סלתו", "הוכפלה", "לבונתו", "או", "דילמא", "מאי", "דגלי", "גלי", "מאי", "דלא", "גלי", "לא", "גלי"]
def paragraph2 : List String := ["ושמן", "בין", "לאבא", "יוסי", "בן", "דוסתאי", "ובין", "לרבנן", "מהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev amount (extend : Bool) (base : Nat) := if extend then 2 * base else base

def inPassage (p : Person) : Bool :=
  if p = «abba-yose-b-dostai» then decide ((words.drop 24).take 4 = ["לאבא", "יוסי", "בן", "דוסתאי"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 7).take 5 = ["מתוך", "שהוכפלה", "סלתו", "הוכפלה", "לבונתו"] ∧
     (words.drop 14).take 3 = ["מאי", "דגלי", "גלי"]) ∧
    (amount x 1 = amount y 1 ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (x : Bool) :
    (inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 22).take 9 = ["ושמן", "בין", "לאבא", "יוסי", "בן", "דוסתאי", "ובין", "לרבנן", "מהו"]) ∧
    ((amount x 3 = 3 ∨ amount x 3 = 6) ∧ (amount x 3 = 6 ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DoublingTheGriddleCakeIngredients
