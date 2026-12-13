import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 36a:2. Rav Ashi admits hearsay in firstborn testimony despite the objection based on a reported exclusive exception.
MODEL: Compare the two scopes for otherwise fit testimony, holding ordinary firsthand cases admissible. Do not identify the ambiguous Rav Asi.
-/
namespace Talmud.HearsayFirstborn
open Catalog

def test (v : Person) (h f : Prop) := v=«rav-ashi» ∧ (¬h ∨ f)

theorem criterion (h f : Prop) :
    test «rav-ashi» h f ∧ ¬(¬h) ↔ h ∧ f := by
  simp [test] at * <;> grind

theorem boundary (h f : Prop) :
    (test «rav-ashi» h f ↔ test «rav-ashi» h (¬f)) ↔ ¬h := by
  simp [test] at * <;> grind

end Talmud.HearsayFirstborn
