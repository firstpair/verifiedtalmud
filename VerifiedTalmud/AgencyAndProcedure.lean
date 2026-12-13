import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:9:1-3. Rav and Rabbi Ḥiyya address opposite mismatches between the enforcing party and the form of enforcement.
MODEL: Fix the maintenance dispute. Test whether one criterion can fit the two mismatches alongside the Mishnah’s ordinary cases.
-/
namespace Talmud.AgencyAndProcedure
open Catalog

def test (v : Person) (jewish directed valid : Prop) := (v=«rav» ∧ jewish ∧ ¬directed ∧ ¬valid) ∨ (v=«rabbi-chiyya» ∧ ¬jewish ∧ directed ∧ valid)

theorem separation (j d v : Prop) :
    test «rav» j d v ∨ test «rabbi-chiyya» j d v ↔ (j ↔ ¬d) ∧ (v ↔ d) := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem noActor :
    ¬∃ f : Prop → Prop, f True ∧ ¬f False ∧ test «rav» True False (f True) ∧ test «rabbi-chiyya» False True (f False) := by
  rintro ⟨f,a,b,c,e⟩; simp [test,a,«rav»,«rabbi-chiyya»] at c e

end Talmud.AgencyAndProcedure
