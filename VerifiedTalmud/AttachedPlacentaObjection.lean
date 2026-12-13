import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 3:4:6. Yose ben Shaul asks Rabbi about attachment in an otherwise excluded case. Rabbi declines the premise while another teaching addresses it.
MODEL: Compare the feasible domain assumed in the exchange with a broadened domain admitting attachment. No medical inference.
-/
namespace Talmud.AttachedPlacentaObjection
open Catalog

def test (v : Person) (questioner : Person) (broaden eligible attached referable : Prop) := v=«rabi» ∧ questioner=«rebbi-yossi-b-shaul» ∧ (eligible ∨ ¬attached ∨ broaden) ∧ (referable → eligible ∨ attached)

theorem criterion (a r : Prop) :
    test «rabi» «rebbi-yossi-b-shaul» True False a r ∧ ¬test «rabi» «rebbi-yossi-b-shaul» False False a r ↔ a := by
  simp [test,«rabi»,«rebbi-yossi-b-shaul»] at * <;> grind

theorem boundary (e a : Prop) :
    test «rabi» «rebbi-yossi-b-shaul» False e a True ↔ e := by
  simp [test,«rabi»,«rebbi-yossi-b-shaul»] at * <;> grind

end Talmud.AttachedPlacentaObjection
