import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 150a:12. Yoḥanan permits attendance at named venues for public business and the passage contrasts personal affairs with permitted concerns.
MODEL: Hold the venue fixed. Compare the public ground with a separately qualifying religious purpose. No blanket ruling on mixed motives.
-/
namespace Talmud.SabbathPublicPurpose
open Catalog

def test (v : Person) (publicMatter commandment privateOnly : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬privateOnly ∧ (publicMatter ∨ commandment)

theorem criterion (p c d : Prop) :
    test «rabbi-yochanan-b-napacha» p c d ∧ ¬test «rabbi-yochanan-b-napacha» False c d ↔ ¬d ∧ p ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (p c d : Prop) :
    test «rabbi-yochanan-b-napacha» p c d ↔ test «rabbi-yochanan-b-napacha» c p d := by
  simp [test] at * <;> grind

end Talmud.SabbathPublicPurpose
