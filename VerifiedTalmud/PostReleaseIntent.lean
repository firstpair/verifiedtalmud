import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 52b:10-11. Abaye distinguishes Rav Yosef’s analogy to working one’s own property from mistaking the former owner of available property.
MODEL: Compare the intent conditions in the two property examples, holding the act and availability fixed. Mistaken former ownership does not exclude an intent to acquire.
-/
namespace Talmud.PostReleaseIntent
open Catalog

def test (v : Person) (i o : Prop) := v=«rav-yosef-b-chiyya» ∧ ¬i ∧ o ∨ v=«abaye» ∧ i ∧ ¬o

theorem criterion (i o : Prop) :
    (test «rav-yosef-b-chiyya» i o ∨ test «abaye» i o) ↔ ¬(i ↔ o) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (i o : Prop) (h : test «abaye» i o) :
    ¬test «rav-yosef-b-chiyya» (¬i) o ∧ ¬test «rav-yosef-b-chiyya» i (¬o) ∧ test «rav-yosef-b-chiyya» (¬i) (¬o) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.PostReleaseIntent
