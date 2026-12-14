import VerifiedTalmud.Catalog
/-! 45b:18. Outcome 0 is death, 1 sterility. Levi, the Amora, saw a man bang his head in the bathhouse and said his brain had dissolved and he would not live, which seems to make such an animal a tereifa. Abaye: Levi did not mean that he would die, only that he would no longer father children. -/
namespace Talmud.BrainDissolvedButNotDead
open Catalog

def words : List String := ["איני", "והא", "לוי", "הוה", "יתיב", "בי", "מסותא", "חזייא", "לההוא", "גברא", "דטרייה", "לרישיה", "אמר", "נתמזמז", "מוחיה", "דדין", "לאו", "דלא", "חיי", "אמר", "אביי", "לא", "לומר", "שאינו", "מוליד"]

abbrev outcome (p : Person) : Nat := if p = «abaye» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 3 = ["והא", "לוי", "הוה"]) else
  if p = «abaye» then decide ((words.drop 19).take 3 = ["אמר", "אביי", "לא"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 6 = ["נתמזמז", "מוחיה", "דדין", "לאו", "דלא", "חיי"]) ∧
    (outcome «levi-b-sisi» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["לא", "לומר", "שאינו", "מוליד"]) ∧
    (outcome «abaye» = 1 ∧ outcome «levi-b-sisi» ≠ outcome «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrainDissolvedButNotDead
