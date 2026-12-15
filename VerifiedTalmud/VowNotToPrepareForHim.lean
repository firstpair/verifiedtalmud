import VerifiedTalmud.Catalog
/-! 93b:6. The first flag marks Rabbi Akiva’s view, the second that she might produce more than she owes him. The first tanna says he need not annul it. The flags are as above. Rabbi Akiva says he should annul it, lest she produce more than is due to him; the vow would take effect on that surplus. -/
namespace Talmud.VowNotToPrepareForHim
open Catalog

def words : List String := ["ר'", "עקיבא", "דתנן", "קונם", "שאני", "עושה", "לפיך", "אינו", "צריך", "להפר", "ר\"ע", "אומר", "יפר", "שמא", "תעדיף", "עליו", "יתר", "מן", "הראוי", "לו"]

abbrev mustAnnul (followsAkiva mightExceed : Bool) : Bool := followsAkiva && mightExceed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ר'", "עקיבא", "דתנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 7 = ["קונם", "שאני", "עושה", "לפיך", "אינו", "צריך", "להפר"]) ∧
    (mustAnnul false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 8 = ["יפר", "שמא", "תעדיף", "עליו", "יתר", "מן", "הראוי", "לו"]) ∧
    (mustAnnul true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.VowNotToPrepareForHim
