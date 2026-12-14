import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 15a:5-6. Rav Yosef’s return ruling encounters the deathbed rule and then the duty to fulfill final wishes.
MODEL: Test both proposed repairs, a healthy sender and return to that sender rather than heirs. Restrict to the two objections in the passage.
-/
namespace Talmud.HealthySenderCorrections
open Catalog

def test (v : Person) (h s : Prop) := v=«rav-yosef-b-chiyya» ∧ (¬(¬h ∨ ¬s))

theorem criterion (h s : Prop) :
    test «rav-yosef-b-chiyya» True s ∧ ¬test «rav-yosef-b-chiyya» h s ↔ ¬h ∧ s := by
  simp [test] at * <;> grind

theorem boundary (h s : Prop) :
    ¬test «rav-yosef-b-chiyya» h True ∧ ¬test «rav-yosef-b-chiyya» True s ↔ ¬h ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.HealthySenderCorrections
