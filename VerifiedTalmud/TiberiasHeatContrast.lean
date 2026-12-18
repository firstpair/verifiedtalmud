import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 41a:21. Rav Hisda contrasts Sabbath exemption and a Paschal violation for cooking in Tiberias water.
MODEL: Model only the two grounds at issue, qualifying fire-derived heat for Sabbath and lack of fire roasting for the Paschal requirement. No equivalence between those thermal tests is assumed.
-/
namespace Talmud.TiberiasHeatContrast
open Catalog

def test (v : Person) (s f r : Prop) := v=«rav-chisda» ∧ (s ∧ f ∨ ¬s ∧ ¬r)

def attribution21 : List String := ["רב", "חייא", "בריה", "דרב", "נתן", "מתני", "לה", "להא", "דרב", "חסדא", "בהדיא", "א\"ר", "חסדא", "המבשל", "בחמי", "טבריא", "בשבת", "פטור", "ופסח", "שבשלו", "בחמי", "טבריא", "חייב", "שעבר", "משום", "צלי", "אש"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-son-of-rav-natan» then decide ((attribution21.drop 0).take 5 = ["רב", "חייא", "בריה", "דרב", "נתן"]) else
  false

theorem criterion (f r : Prop) :
    (participant «rav-hiyya-son-of-rav-natan» = true) ∧
    (¬test «rav-chisda» True f r ∧ test «rav-chisda» False f r ↔ ¬f ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    (participant «rav-hiyya-son-of-rav-natan» = true) ∧
    ((test «rav-chisda» True f r ↔ test «rav-chisda» False f r) ↔ (f ↔ ¬r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TiberiasHeatContrast
