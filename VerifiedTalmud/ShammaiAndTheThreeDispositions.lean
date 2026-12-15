import VerifiedTalmud.Catalog
/-! 133b:13. Each flag records power to recover property. Read the reply to Shammai in its explicit conditional direction. An inference in the opposite direction requires an additional premise about common authority. -/
namespace Talmud.ShammaiAndTheThreeDispositions
open Catalog

def words : List String := ["בא", "עליו", "שמאי", "במקלו", "ותרמילו", "א\"ל", "שמאי", "אם", "אתה", "יכול", "להוציא", "את", "מה", "שמכרתי", "ומה", "שהקדשתי", "אתה", "יכול", "להוציא", "מה", "שהחזרתי"]

abbrev argument (sale consecration gift : Bool) := (sale && consecration) = true → gift = true

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 2).take 1 = ["שמאי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «shammai» = true ∧
     (words.drop 7).take 9 = ["אם", "אתה", "יכול", "להוציא", "את", "מה", "שמכרתי", "ומה", "שהקדשתי"] ∧
     (words.drop 16).take 5 = ["אתה", "יכול", "להוציא", "מה", "שהחזרתי"]) ∧
    (argument true true g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «shammai» = true ∧
     (words.drop 16).take 5 = ["אתה", "יכול", "להוציא", "מה", "שהחזרתי"]) ∧
    (argument false false true ∧ argument false false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaiAndTheThreeDispositions
