import VerifiedTalmud.Catalog
/-! 36b:1–2. The flags mark a prohibition that is full-fledged and a person who ate the carcass. Lashes follow only from a full-fledged prohibition. For him the prohibition is not full-fledged, so eating brings no lashes; on the other view (written as an abbreviation for Rabbi Akiva) it does. -/
namespace Talmud.NevelaProhibitionFullOrNot
open Catalog

def paragraph1 : List String := ["בלאו", "דנבילה", "קא", "מיפלגי"]
def paragraph2 : List String := ["ר\"ע", "סבר", "לאו", "מעליא", "הוא", "ורבי", "יוסי", "הגלילי", "סבר", "לאו", "לאו", "מעליא", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev flogged (fullProhibition ate : Bool) := fullProhibition && ate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 9).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 4 = ["בלאו", "דנבילה", "קא", "מיפלגי"]) ∧
    (flogged f a = true ↔ f = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 9).take 8 = ["ורבי", "יוסי", "הגלילי", "סבר", "לאו", "לאו", "מעליא", "הוא"]) ∧
    (flogged false a = false ∧ flogged true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NevelaProhibitionFullOrNot
