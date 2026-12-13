import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 41a:21. Rav Hisda contrasts Sabbath exemption and a Paschal violation for cooking in Tiberias water.
MODEL: Model only the two grounds at issue, qualifying fire-derived heat for Sabbath and lack of fire roasting for the Paschal requirement. No equivalence between those thermal tests is assumed.
-/
namespace Talmud.TiberiasHeatContrast
open Catalog

def test (v : Person) (s f r : Prop) := v=«rav-chisda» ∧ (s ∧ f ∨ ¬s ∧ ¬r)

theorem criterion (f r : Prop) :
    ¬test «rav-chisda» True f r ∧ test «rav-chisda» False f r ↔ ¬f ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    (test «rav-chisda» True f r ↔ test «rav-chisda» False f r) ↔ (f ↔ ¬r) := by
  simp [test] at * <;> grind

end Talmud.TiberiasHeatContrast
