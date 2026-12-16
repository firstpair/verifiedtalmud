import VerifiedTalmud.Catalog
/-! 75b:15. The aligned explanation identifies Shmuel. In the row of ten the ninth serves only the innermost resident. The test counts residents served beyond a house. The second opinion excludes a gatehouse serving just one resident. Both readings treat a passage used by several as a gatehouse. -/
namespace Talmud.OneResidentBeyondTheGatehouse
open Catalog

def words : List String := ["במאי", "קמיפלגי", "מר", "סבר", "בית", "שער", "דיחיד", "שמיה", "בית", "שער", "ומ\"ס", "לא", "שמי'", "בית", "שער"]

abbrev passage598 (shmuel : Bool) (beyond : Nat) := if shmuel then 1 ≤ beyond else 2 ≤ beyond

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["מר", "סבר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["ומ\"ס"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 8 = ["מר", "סבר", "בית", "שער", "דיחיד", "שמיה", "בית", "שער"]) ∧
    (passage598 true (10-9) ∧ ¬ passage598 true (10-10)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["ומ\"ס", "לא", "שמי'", "בית", "שער"]) ∧
    ((passage598 true n ∧ ¬ passage598 false n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [passage598] <;> omega

end Talmud.OneResidentBeyondTheGatehouse
