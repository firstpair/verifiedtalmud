import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 101a:21-23. Rav Nahman and Rav Sheshet differ over taking back the building materials, and the houses are reported in two ways.
MODEL: Let d select the split tradition, h the House of Hillel. Test compatibility of a ruling with the selected report rather than attributing a school allegiance.
-/
namespace Talmud.RuinRemovalTraditions
open Catalog

def test (v : Person) (d h : Prop) := (v=«rav-nachman-b-yaakov» ∧ (¬d ∨ ¬h)) ∨ (v=«rav-sheshet» ∧ d ∧ h)

theorem criterion (d h : Prop) :
    (test «rav-nachman-b-yaakov» d h ↔ ¬test «rav-sheshet» d h) ∧ (test «rav-sheshet» d h → ¬test «rav-sheshet» d (¬h)) := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

theorem boundary (d : Prop) :
    test «rav-nachman-b-yaakov» d False ∧ test «rav-nachman-b-yaakov» d True ↔ ¬d := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

end Talmud.RuinRemovalTraditions
