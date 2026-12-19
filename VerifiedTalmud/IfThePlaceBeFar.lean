import VerifiedTalmud.Catalog
/-! 12a:1. Asked. If the place is far. -/
namespace Talmud.IfThePlaceBeFar
open Catalog

def words : List String := ["א\"ל", "מי", "קרינא", "ביה", "(דברים", "יב,", "כא)", "כי", "ירחק", "ממך", "המקום", "וזבחת"]

abbrev applies4025 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["א\"ל", "מי", "קרינא", "ביה"]) ∧
    (applies4025 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["כי", "ירחק", "ממך", "המקום", "וזבחת"]) ∧
    (applies4025 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfThePlaceBeFar
