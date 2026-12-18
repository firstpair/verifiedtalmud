import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 59b:6-7. The ruling rejects Rav Ahai’s prohibition yet preserves a caution honoring him.
MODEL: Let p mean legal permission, h presence of Rav Ahai, r observance of the caution, and e eating. Follow the English reading of the caution as refraining in his presence. Permission does not compel consumption.
-/
namespace Talmud.KarkozRespectDistinction
open Catalog

def test (v : Person) (p h r e : Prop) := v=«rav-achai» ∧ (p ∧ (h ∧ r → ¬e))

def attribution6 : List String := ["והיינו", "ספיקא", "דעיזא", "כרכוז", "ההיא", "עיזא", "כרכוז", "דהואי", "בי", "ריש", "גלותא", "דעקור", "מלא", "צנא", "דתרבא", "מינה", "רב", "אחאי", "אסר", "רב", "שמואל", "בריה", "דרבי", "אבהו", "אכל", "מיניה", "קרי", "אנפשיה", "(משלי", "יח,", "כ)", "מפרי", "פי", "איש", "תשבע", "בטנו"]

def participant (p : Person) : Bool :=
  if p = «rav-shmuel-b-rabbi-abahu» then decide ((attribution6.drop 19).take 5 = ["רב", "שמואל", "בריה", "דרבי", "אבהו"]) else
  false

theorem criterion (p h r : Prop) (q : test «rav-achai» p h r True) :
    (participant «rav-shmuel-b-rabbi-abahu» = true) ∧
    (p ∧ (h → ¬r) ∧ test «rav-achai» p h r False) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p h : Prop) :
    (participant «rav-shmuel-b-rabbi-abahu» = true) ∧
    (test «rav-achai» p h True False ∧ ¬test «rav-achai» p h True True ↔ p ∧ h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.KarkozRespectDistinction
