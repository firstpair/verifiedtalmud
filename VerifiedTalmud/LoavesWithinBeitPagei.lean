import VerifiedTalmud.Catalog
/-! 78b:4. Assume the other requirements are met. Beyond the wall of Beit Pagei the loaves fail the location test. Within the permitted area the loaves can be outside the courtyard. Proximity adds no further condition. -/
namespace Talmud.LoavesWithinBeitPagei
open Catalog

def words : List String := ["ורבי", "יוחנן", "אמר", "חוץ", "לחומת", "בית", "פאגי", "אבל", "חוץ", "לעזרה", "קדוש", "ולא", "בעינן", "על", "בסמוך"]

abbrev consecrated (withinWall _near : Bool) := withinWall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["חוץ", "לחומת", "בית", "פאגי"]) ∧
    (consecrated false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["אבל", "חוץ", "לעזרה", "קדוש", "ולא", "בעינן", "על", "בסמוך"]) ∧
    (consecrated true n = true ∧ consecrated true false ≠ consecrated false false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.LoavesWithinBeitPagei
