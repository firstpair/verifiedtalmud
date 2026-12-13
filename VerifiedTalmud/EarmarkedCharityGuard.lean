import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 93a:18-19. Rav Yosef answers Abaye’s distribution objection by pointing to fixed entitlements of the poor of Pumbedita.
MODEL: Hold the negligent loss fixed when comparing an open charity distribution with an earmarked trust. The gate models only the objection to treating custody as safekeeping.
-/
namespace Talmud.EarmarkedCharityGuard
open Catalog

def test (v w : Person) (n d f : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«abaye» ∧ (n ∧ (¬d ∨ f))

theorem criterion (n d : Prop) :
    test «rav-yosef-b-chiyya» «abaye» n d True ∧ ¬test «rav-yosef-b-chiyya» «abaye» n d False ↔ n ∧ d := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (d f : Prop) (h : test «rav-yosef-b-chiyya» «abaye» True d f) :
    (¬test «rav-yosef-b-chiyya» «abaye» True (¬d) f ↔ ¬f) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.EarmarkedCharityGuard
