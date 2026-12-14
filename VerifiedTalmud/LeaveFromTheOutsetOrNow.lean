import VerifiedTalmud.Catalog
/-! 36b:3–4. The flags mark the prohibition of a carcass and the verse “you shall leave.” Abaye says all agree about the first. Value 1 is “from the outset” and 2 is “from now.” -/
namespace Talmud.LeaveFromTheOutsetOrNow
open Catalog

def paragraph3 : List String := ["אביי", "אמר", "דכ\"ע", "לאו", "דנבילה", "לאו", "מעליא", "הוי", "והכא", "בתעזוב", "קא", "מיפלגי"]
def paragraph4 : List String := ["דרבי", "עקיבא", "סבר", "תעזוב", "מעיקרא", "משמע", "ורבי", "יוסי", "הגלילי", "סבר", "השתא", "משמע"]

def words : List String := paragraph3 ++ paragraph4
abbrev disputed (carcassLaw leaveVerse : Bool) := !carcassLaw && leaveVerse
abbrev reads (p : Person) : Nat := if p = «rabbi-akiva» then 1 else if p = «rabbi-yose-hagelili» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 12).take 2 = ["דרבי", "עקיבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 19).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 8).take 4 = ["והכא", "בתעזוב", "קא", "מיפלגי"]) ∧
    (disputed c true = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 15).take 3 = ["תעזוב", "מעיקרא", "משמע"] ∧
     (words.drop 22).take 2 = ["השתא", "משמע"]) ∧
    (reads «rabbi-akiva» = 1 ∧ reads «rabbi-yose-hagelili» = 2 ∧ reads «rabbi-akiva» ≠ reads «rabbi-yose-hagelili») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeaveFromTheOutsetOrNow
