import VerifiedTalmud.Catalog
/-! 17b:1. Consider the Sages’ concern in contrast to Rabbi’s permission. A remedy counts only if it can be completed before entry. Compare the availability of an immediate remedy with its absence, holding the initial condition fixed. -/
namespace Talmud.ReadinessForImmediateService
open Catalog

def words : List String := ["כרבי", "מכלל", "דרבנן", "אסרי", "מ\"ט", "מהרה", "יבנה", "בית", "המקדש", "ובעינן", "כהן", "הראוי", "לעבודה", "וליכא", "הכא", "אפשר", "דמספר", "ועייל"]

abbrev ready (obstacle immediateRemedy : Bool) := !obstacle || immediateRemedy

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["כרבי"]) else
  false

theorem textualCase (o r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 9 = ["מהרה", "יבנה", "בית", "המקדש", "ובעינן", "כהן", "הראוי", "לעבודה", "וליכא"]) ∧
    (ready o r = false ↔ o = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["הכא", "אפשר", "דמספר", "ועייל"]) ∧
    (ready o true ≠ ready o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ReadinessForImmediateService
