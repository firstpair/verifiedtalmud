import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 8:7:2. Rabbi Zeira confines disagreement to unspecified intent. Rabbi treats silence as separate claims of honor.
MODEL: Within Zeira’s explanation compare the Sages’ permissive default with Rabbi’s restrictive one. Keep explicit agreement on one person’s honor distinct.
-/
namespace Talmud.UnspecifiedHonor
open Catalog

def test (v w : Person) (r e c : Prop) := v=«rav-zera» ∧ w=«rabi» ∧ (e ∧ c ∨ ¬e ∧ ¬r)

theorem criterion (e c : Prop) :
    test «rav-zera» «rabi» False e c ∧ ¬test «rav-zera» «rabi» True e c ↔ ¬e := by
  simp [test,«rav-zera»,«rabi»] at * <;> grind

theorem boundary (e c : Prop) :
    test «rav-zera» «rabi» True e c ∧ test «rav-zera» «rabi» False e c ↔ e ∧ c := by
  simp [test,«rav-zera»,«rabi»] at * <;> grind

end Talmud.UnspecifiedHonor
