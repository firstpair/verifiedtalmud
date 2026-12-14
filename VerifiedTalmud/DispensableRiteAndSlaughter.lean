import VerifiedTalmud.Catalog
/-! 14b:4–5. The first flag marks a rite that can be dispensed with, such as conveying the blood. The second marks an act classed as a sacrificial rite. Slaughter cannot be dispensed with, but it is not classed as a rite. -/
namespace Talmud.DispensableRiteAndSlaughter
open Catalog

def paragraph4 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "הולכה", "בזר", "מחלוקת", "ר'", "שמעון", "ורבנן", "רבי", "שמעון", "דאמר", "עבודה", "שאפשר", "לבטלה", "לאו", "עבודה", "היא", "כשרה", "בזר", "לרבנן", "פסולה"]
def paragraph5 : List String := ["א\"ל", "אביי", "והא", "שחיטה", "דעבודה", "שא\"א", "לבטלה", "וכשרה", "בזר", "א\"ל", "שחיטה", "לאו", "עבודה", "היא"]

def words : List String := paragraph4 ++ paragraph5
abbrev fitByNonPriest (dispensable countsAsRite : Bool) := dispensable || !countsAsRite

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["ורב", "יוסף"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["רבי", "שמעון", "דאמר"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 6 = ["עבודה", "שאפשר", "לבטלה", "לאו", "עבודה", "היא"]) ∧
    (fitByNonPriest d r = false ↔ d = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 4 = ["שחיטה", "לאו", "עבודה", "היא"]) ∧
    (fitByNonPriest d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DispensableRiteAndSlaughter
