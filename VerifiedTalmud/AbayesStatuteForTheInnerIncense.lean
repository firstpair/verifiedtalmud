import VerifiedTalmud.Catalog
/-! 109b:13. The inner incense service is within the statute. Under the aligned explanation this requires the specified handful. Hold every other condition fixed. Only the amount test is modeled. -/
namespace Talmud.AbayesStatuteForTheInnerIncense
open Catalog

def words : List String := ["א\"ל", "אביי", "והא", "כי", "קא", "כתיבא", "חוקה", "בהקטרה", "דפנים", "הוא", "דכתיב"]

abbrev objector := «abaye»
abbrev passes (statute exactAmount : Bool) := !statute || exactAmount

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["א\"ל", "אביי"] ∧
     (words.drop 6).take 5 = ["חוקה", "בהקטרה", "דפנים", "הוא", "דכתיב"]) ∧
    (objector = «abaye» ∧ passes true false = false ∧ passes true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["חוקה", "בהקטרה", "דפנים", "הוא", "דכתיב"]) ∧
    (passes true a ≠ passes false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbayesStatuteForTheInnerIncense
