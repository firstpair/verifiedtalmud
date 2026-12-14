import VerifiedTalmud.Catalog
/-! 33a:10. The flag marks a person who in turn renders garments impure. Rav Asi answers Rav Aḥai from the wording of the verse. The model keeps only the distinction in the objection. -/
namespace Talmud.LighterImpurityReading
open Catalog

def words : List String := ["פריך", "רב", "אחאי", "אימא", "נתקו", "הכתוב", "מטומאה", "חמורה", "והביאו", "לטומאה", "קלה", "דלא", "ליטמא", "אדם", "לטמויי", "בגדים", "אבל", "אדם", "ובגדים", "ליטמא", "אמר", "רב", "אסי", "יטמא", "טומאה", "קלה", "משמע"]

abbrev light (chained : Bool) := !chained

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 2).take 1 = ["אחאי"]) else
  if p = «rav-assi» then decide ((words.drop 22).take 1 = ["אסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 11).take 5 = ["דלא", "ליטמא", "אדם", "לטמויי", "בגדים"]) ∧
    (light c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 23).take 4 = ["יטמא", "טומאה", "קלה", "משמע"]) ∧
    (light a = light b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LighterImpurityReading
