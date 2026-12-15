import VerifiedTalmud.Catalog
/-! 113a:17. Bodies originally present and subsequently removed leave the same observation as initial absence. This simplified alternative allows only prior absence or removal. Ruling out removal is necessary to infer prior absence from the observation alone. -/
namespace Talmud.TheMissingGravesInference
open Catalog

def words : List String := ["מדקאמר", "הכי", "לאו", "למימרא", "דלא", "הוו", "ולטעמיך", "הרוגי", "נבוכדנצר", "הכי", "נמי", "דלא", "הוו", "אלא", "הוו", "ופנינהו", "הכא", "נמי", "הוו", "ופנינהו", "ואי", "אפנו"]

abbrev stillPresent (original removed : Bool) := original && !removed

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 8).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase  :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 7).take 6 = ["הרוגי", "נבוכדנצר", "הכי", "נמי", "דלא", "הוו"] ∧
     (words.drop 13).take 3 = ["אלא", "הוו", "ופנינהו"]) ∧
    (stillPresent true true = stillPresent false false ∧ stillPresent true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 16).take 4 = ["הכא", "נמי", "הוו", "ופנינהו"]) ∧
    ((stillPresent p false = false ↔ p = false) ∧ stillPresent p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheMissingGravesInference
