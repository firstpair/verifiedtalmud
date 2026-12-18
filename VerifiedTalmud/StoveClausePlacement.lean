import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 37a:2. Rav Hama bar Gurya reports Rav’s distinction between the inside and the top, which need not govern the opening clause.
MODEL: Record the objection as a constraint. The distinction requires returning wherever it attaches. Let o mean attachment to the opening and r its interpretation as returning. The closing already specifies returning. Assume the top is allowed and the inside excluded.
-/
namespace Talmud.StoveClausePlacement
open Catalog

def test (v w : Person) (o r t d : Prop) := v=«rav-hama-b-gurya» ∧ w=«rav» ∧ ((o → r) ∧ t ∧ ¬d)

def attribution2 : List String := ["ת\"ש", "דאמר", "ר'", "חלבו", "א\"ר", "חמא", "בר", "גוריא", "אמר", "רב", "לא", "שנו", "אלא", "על", "גבה", "אבל", "לתוכה", "אסור", "אי", "אמרת", "בשלמא", "להחזיר", "תנן", "היינו", "דשני", "בין", "תוכה", "לעל", "גבה", "אלא", "אי", "אמרת", "לשהות", "תנן", "מה", "לי", "תוכה", "מה", "לי", "על", "גבה", "מי", "סברת", "ר'", "חלבו", "ארישא", "קאי", "אסיפא", "קאי", "ובית", "הלל", "אומרים", "אף", "מחזירין", "ואמר", "ר'", "חלבו", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "לא", "שנו", "אלא", "על", "גבה", "אבל", "תוכה", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((attribution2.drop 1).take 3 = ["דאמר", "ר'", "חלבו"]) else
  false

theorem criterion (o r t d : Prop) (q : test «rav-hama-b-gurya» «rav» o r t d) (k : ¬r) :
    (participant «rabbi-helbo» = true) ∧
    (¬o ∧ test «rav-hama-b-gurya» «rav» o True t d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-hama-b-gurya»,«rav»] at * <;> grind

theorem boundary (o t d : Prop) :
    (participant «rabbi-helbo» = true) ∧
    (test «rav-hama-b-gurya» «rav» o True t d ∧ test «rav-hama-b-gurya» «rav» o False t d ↔ ¬o ∧ t ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-hama-b-gurya»,«rav»] at * <;> grind

end Talmud.StoveClausePlacement
