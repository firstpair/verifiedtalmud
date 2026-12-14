import VerifiedTalmud.Catalog
/-! 19a:8–9. The first flag marks a villager, the second one who intends to return home. Rava rules that a villager reads with the townspeople either way. Abaye objects from a baraita that the Gemara reads as speaking of a villager. A visitor who is not a villager keeps his own day only if he intends to return. -/
namespace Talmud.VillagerInTheTownOnPurim
open Catalog

def paragraph8 : List String := ["ואמר", "רבא", "בן", "כפר", "שהלך", "לעיר", "בין", "כך", "ובין", "כך", "קורא", "עמהן", "מאי", "טעמא", "האי", "כבני", "העיר", "בעי", "למקרי", "ורבנן", "הוא", "דאקילו", "על", "הכפרים", "כדי", "שיספקו", "מים", "ומזון", "לאחיהם", "שבכרכין", "הני", "מילי", "כי", "איתיה", "בדוכתיה", "אבל", "כי", "איתיה", "בעיר", "כבני", "עיר", "בעי", "למקרי"]
def paragraph9 : List String := ["איתיביה", "אביי", "בן", "כרך", "שהלך", "לעיר", "בין", "כך", "ובין", "כך", "קורא", "כמקומו", "בן", "כרך", "ס\"ד", "באם", "עתיד", "לחזור", "תליא", "מילתא", "אלא", "לאו", "בן", "כפר"]

def words : List String := paragraph8 ++ paragraph9
abbrev readsWithTown (villager returning : Bool) := villager || !returning

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 43).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 10 = ["בן", "כפר", "שהלך", "לעיר", "בין", "כך", "ובין", "כך", "קורא", "עמהן"]) ∧
    (readsWithTown true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (v r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 10 = ["בן", "כרך", "שהלך", "לעיר", "בין", "כך", "ובין", "כך", "קורא", "כמקומו"]) ∧
    (readsWithTown v r = false ↔ (v = false ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.VillagerInTheTownOnPurim
