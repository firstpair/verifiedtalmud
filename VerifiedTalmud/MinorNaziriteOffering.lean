import VerifiedTalmud.Catalog
/-! 29a:10–11. Code a received law about the nazirite as zero and training in the commandments as one. The second flag marks a ban of Torah rank. The answer denies that rank. -/
namespace Talmud.MinorNaziriteOffering
open Catalog

def paragraph10 : List String := ["בשלמא", "לרבי", "יוחנן", "דאמר", "הלכה", "היא", "בנזיר", "אהכי", "מגלח", "מייתי", "קרבן"]
def paragraph11 : List String := ["אלא", "לרבי", "יוסי", "ברבי", "חנינא", "אמר", "ריש", "לקיש", "כדי", "לחנכו", "במצות", "הא", "קא", "מייתי", "חולין", "לעזרה", "קסבר", "חולין", "בעזרה", "לאו", "דאורייתא"]

def words : List String := paragraph10 ++ paragraph11
abbrev reason (p : Person) : Option Nat := if p = «rabbi-yochanan-b-napacha» then some 0 else if p = «rabbi-shimon-b-lakish» then some 1 else none
abbrev problem (trainingOnly biblicalBan : Bool) := trainingOnly && biblicalBan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 13).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 3 = ["הלכה", "היא", "בנזיר"]) ∧
    (reason «rabbi-yochanan-b-napacha» = some 0 ∧ reason «rabbi-shimon-b-lakish» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 5 = ["קסבר", "חולין", "בעזרה", "לאו", "דאורייתא"]) ∧
    (problem true b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MinorNaziriteOffering
