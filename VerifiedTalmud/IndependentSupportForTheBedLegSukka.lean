import VerifiedTalmud.Catalog
/-! 21b:10. Fix an otherwise fit sukka resting on the legs of a bed. Vary whether it could stand without them. His objection applies when the structure relies on the bed to stand. -/
namespace Talmud.IndependentSupportForTheBedLegSukka
open Catalog

def words : List String := ["מתני׳", "הסומך", "סוכתו", "בכרעי", "המטה", "כשרה", "ר'", "יהודה", "אומר", "אם", "אינה", "יכולה", "לעמוד", "בפני", "עצמה", "פסולה:"]

abbrev passes (requireIndependent stands : Bool) := !requireIndependent || stands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["הסומך", "סוכתו", "בכרעי", "המטה", "כשרה"]) ∧
    (passes false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 10 = ["ר'", "יהודה", "אומר", "אם", "אינה", "יכולה", "לעמוד", "בפני", "עצמה", "פסולה:"]) ∧
    (passes false s ≠ passes true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IndependentSupportForTheBedLegSukka
