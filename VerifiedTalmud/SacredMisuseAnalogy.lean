import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 84a:11-12. Rabbi Abbahu explains Rabbi Yehuda HaNasi’s inference from terumah while the Sages invoke an exclusion.
MODEL: Test transfer of the additional heavenly consequence through the shared expression, leaving the underlying warning in place. Apply the exclusion only on the competing reading.
-/
namespace Talmud.SacredMisuseAnalogy
open Catalog

def test (v w : Person) (a e i : Prop) := v=«rabbi-abahu» ∧ w=«rabi» ∧ (i ∧ a ∧ ¬e)

theorem criterion (a i : Prop) :
    test «rabbi-abahu» «rabi» a False i ∧ ¬test «rabbi-abahu» «rabi» a True i ↔ i ∧ a := by
  simp [test,«rabbi-abahu»,«rabi»] at * <;> grind

theorem boundary (a e i : Prop) (h : ¬test «rabbi-abahu» «rabi» a e i) (q : test «rabbi-abahu» «rabi» a False i) :
    e ∧ ¬test «rabbi-abahu» «rabi» True e True := by
  simp [test,«rabbi-abahu»,«rabi»] at * <;> grind

end Talmud.SacredMisuseAnalogy
