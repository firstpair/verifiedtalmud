import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 26a:6-7. Rabbi Yohanan ben Nuri tests Rabbi Tarfon’s olive-only restriction against regions with other supplies.
MODEL: Assume olive oil is eligible. For a locality let o denote access to it and s access to an otherwise permitted alternative. Test whether a usable option remains.
-/
namespace Talmud.RegionalLightingOptions
open Catalog

def test (v : Person) (o s : Prop) := v=«rabbi-tarfon» ∧ o ∨ v=«rabbi-yohanan-b-nuri» ∧ (o ∨ s)

theorem criterion (o s : Prop) :
    test «rabbi-yohanan-b-nuri» o s ∧ ¬test «rabbi-tarfon» o s ↔ s ∧ ¬o := by
  simp [test,«rabbi-tarfon»,«rabbi-yohanan-b-nuri»] at * <;> grind

theorem boundary (o s a b : Prop) :
    (test «rabbi-yohanan-b-nuri» o s ∧ test «rabbi-yohanan-b-nuri» a b ∧ ¬(test «rabbi-tarfon» o s ∧ test «rabbi-tarfon» a b)) ↔ (o ∨ s) ∧ (a ∨ b) ∧ (¬o ∨ ¬a) := by
  simp [test,«rabbi-tarfon»,«rabbi-yohanan-b-nuri»] at * <;> grind

end Talmud.RegionalLightingOptions
