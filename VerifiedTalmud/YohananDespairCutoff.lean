import VerifiedTalmud.Catalog
/-! 68b:7–8. Fix the subsequent act and the other conditions. Compare whether liability for that act is imposed under the two named positions. Within the two encoded positions, only Resh Lakish changes the outcome at the boundary. -/
namespace Talmud.YohananDespairCutoff
open Catalog

def paragraph7 : List String := ["לאחר", "יאוש", "מאי", "ר'", "יוחנן", "אמר", "חייב", "וריש", "לקיש", "אמר", "פטור"]
def paragraph8 : List String := ["רבי", "יוחנן", "אמר", "חייב", "חיוביה", "בין", "לפני", "יאוש", "בין", "לאחר", "יאוש", "ריש", "לקיש", "אמר", "פטור", "חיוביה", "לפני", "יאוש", "הוא", "אבל", "לאחר", "יאוש", "קנה", "ושלו", "הוא", "טובח", "ושלו", "הוא", "מוכר"]

def words : List String := paragraph7 ++ paragraph8
def assessed (p : Person) (afterDespair : Bool) := decide (p = «rabbi-yochanan-b-napacha») || (decide (p = «rabbi-shimon-b-lakish») && !afterDespair)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 1 = ["לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["לאחר", "יאוש", "מאי"] ∧
     (words.drop 11).take 11 = ["רבי", "יוחנן", "אמר", "חייב", "חיוביה", "בין", "לפני", "יאוש", "בין", "לאחר", "יאוש"] ∧
     (words.drop 22).take 4 = ["ריש", "לקיש", "אמר", "פטור"]) ∧
    (assessed «rabbi-yochanan-b-napacha» d ≠ assessed «rabbi-shimon-b-lakish» d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Person) (h : p = «rabbi-shimon-b-lakish» ∨ p = «rabbi-yochanan-b-napacha») :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 8 = ["חיוביה", "לפני", "יאוש", "הוא", "אבל", "לאחר", "יאוש", "קנה"]) ∧
    ((assessed p false ≠ assessed p true) ↔ p = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  rcases h with rfl | rfl <;> decide

end Talmud.YohananDespairCutoff
