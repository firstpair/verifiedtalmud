import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:2:5. Rabbi Yohanan ben Nuri challenges Rabbi Tarfon’s exclusive olive-oil rule with regional availability.
MODEL: Assume olive is approved. Distinguish availability of another oil from its inclusion among earlier permissions.
-/
namespace Talmud.LightingOilAvailability
open Catalog

def test (v : Person) (o a p : Prop) := (v=«rabbi-tarfon» ∧ o) ∨ (v=«rabbi-yohanan-b-nuri» ∧ (o ∨ a ∧ p))

theorem criterion (o a p : Prop) :
    test «rabbi-yohanan-b-nuri» o a p ∧ ¬test «rabbi-tarfon» o a p ↔ ¬o ∧ a ∧ p := by
  simp [test,«rabbi-tarfon»,«rabbi-yohanan-b-nuri»] at * <;> grind

theorem boundary (o a : Prop) :
    (test «rabbi-tarfon» o a True ↔ test «rabbi-yohanan-b-nuri» o a True) ∧ (test «rabbi-tarfon» o a False ↔ test «rabbi-yohanan-b-nuri» o a False) ↔ o ∨ ¬a := by
  simp [test,«rabbi-tarfon»,«rabbi-yohanan-b-nuri»] at * <;> grind

end Talmud.LightingOilAvailability
