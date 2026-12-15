import VerifiedTalmud.Catalog
/-! 65b:6–7. A duct hollowed out and afterwards attached invalidates the bath, being a vessel; one attached and then hollowed does not. The first flag marks hollowing before attachment, the second its attachment. Perhaps Rabbi Eliezer holds that a seller sells generously and the Rabbis that he sells sparingly. The function is true for the Sage who holds the seller generous; the ר"א of the paragraph is Rabbi Eliezer, as ר' אליעזר spells out. -/
namespace Talmud.DuctHollowedThenFixed
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "צינור", "שחקקו", "ולבסוף", "קבעו", "פוסל", "את", "המקוה", "קבעו", "ולבסוף", "חקקו", "אינו", "פוסל", "את", "המקוה", "מני", "לא", "ר'", "אליעזר", "ולא", "רבנן"]
def paragraph7 : List String := ["הי", "ר'", "אליעזר", "אילימא", "ר\"א", "דבית", "דלמא", "היינו", "טעמא", "דר\"א", "סבר", "מוכר", "בעין", "יפה", "מוכר", "ורבנן", "סברי", "מוכר", "בעין", "רעה", "מוכר"]

def words : List String := paragraph6 ++ paragraph7
abbrev invalidates (hollowedFirst attached : Bool) : Bool := hollowedFirst && attached
abbrev sellsGenerously (sage : Person) : Bool := decide (sage = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 7 = ["צינור", "שחקקו", "ולבסוף", "קבעו", "פוסל", "את", "המקוה"]) ∧
    (invalidates true a = a ∧ invalidates false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 4 = ["מוכר", "בעין", "יפה", "מוכר"]) ∧
    (sellsGenerously «rabbi-eliezer-b-hyrcanus» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DuctHollowedThenFixed
