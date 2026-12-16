import VerifiedTalmud.Catalog
/-! 65a:7. Pepper for breath and salt for tooth pain are named before the disputed example. The list records the textual examples, without medical recommendations. The alternatives for the open clause are ginger and cinnamon. An item in both enumerations must be one of the first two. -/
namespace Talmud.PepperSaltAndTwoReadings
open Catalog

def words : List String := ["בפלפל", "ובגלגל", "מלח:", "פלפל", "לריח", "הפה", "גלגל", "מלח", "לדורשיני:", "וכל", "דבר", "שנותנת", "לתוך", "פיה:", "זנגבילא", "אי", "נמי", "דרצונא:"]

inductive Item849 where | pepper | salt | ginger | cinnamon deriving DecidableEq
open Item849
abbrev examples849 (alt : Bool) := [pepper, salt, if alt then cinnamon else ginger]

theorem textualCase (alt : Bool) :
    ((words.drop 3).take 6 = ["פלפל", "לריח", "הפה", "גלגל", "מלח", "לדורשיני:"]) ∧
    (pepper ∈ examples849 alt ∧ salt ∈ examples849 alt) := by
  refine ⟨by decide, ?_⟩
  cases alt <;> decide

theorem consequence (x : Item849) :
    ((words.drop 14).take 4 = ["זנגבילא", "אי", "נמי", "דרצונא:"]) ∧
    ((x ∈ examples849 false ∧ x ∈ examples849 true) ↔ x = pepper ∨ x = salt) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PepperSaltAndTwoReadings
