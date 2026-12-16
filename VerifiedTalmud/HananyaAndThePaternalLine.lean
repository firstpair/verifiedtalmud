import VerifiedTalmud.Catalog
/-! 17a:8. The objection proposes using the ordinary parent and offspring dispute. Maternal descent is common ground and the paternal case separates the positions. Hananya includes the paternal case. Whether the unusual birth dispute reduces to this difference is precisely the question. -/
namespace Talmud.HananyaAndThePaternalLine
open Catalog

def words : List String := ["אי", "הכי", "ליפלגו", "בחוששין", "לזרע", "האב", "בעלמא", "בפלוגתא", "דחנניה", "ורבנן"]

abbrev included554 (hananya paternal : Bool) := !paternal || hananya

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 8).take 1 = ["דחנניה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «hananyah» = true ∧
     (words.drop 0).take 7 = ["אי", "הכי", "ליפלגו", "בחוששין", "לזרע", "האב", "בעלמא"]) ∧
    (included554 true p ≠ included554 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «hananyah» = true ∧
     (words.drop 7).take 3 = ["בפלוגתא", "דחנניה", "ורבנן"]) ∧
    (included554 h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HananyaAndThePaternalLine
