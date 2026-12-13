import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 50a:11-16. Rav Yosef and Rav Ashi offer different ways of avoiding division of the baraita between speakers.
MODEL: Test the availability of the two proposed readings only. The first keeps the initial domain private. The second uses widening of the public area in the later clause. Both retain the foundations distinction.
-/
namespace Talmud.PrivatePitHarmonization
open Catalog

def test (v : Person) (p w f : Prop) := f ∧ (v=«rav-yosef-b-chiyya» ∧ p ∨ v=«rav-ashi» ∧ w)

theorem criterion (p w f : Prop) :
    test «rav-yosef-b-chiyya» p w f ∧ ¬test «rav-ashi» p w f ↔ p ∧ ¬w ∧ f := by
  simp [test,«rav-yosef-b-chiyya»,«rav-ashi»] at * <;> grind

theorem boundary (p w f : Prop) (q : test «rav-yosef-b-chiyya» p w f ∨ test «rav-ashi» p w f) :
    (test «rav-yosef-b-chiyya» p w f ↔ test «rav-ashi» p w f) ↔ p ∧ w := by
  simp [test,«rav-yosef-b-chiyya»,«rav-ashi»] at * <;> grind

end Talmud.PrivatePitHarmonization
