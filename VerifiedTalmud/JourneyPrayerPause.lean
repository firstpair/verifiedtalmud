import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 30a:2. Rav Ḥisda says to stand for the journey prayer. Rav Sheshet accepts walking.
MODEL: Restrict to an eligible journey already begun. Model time needed for an uninterrupted prayer at rest or in motion, omitting the disputed parasang condition.
-/
namespace Talmud.JourneyPrayerPause
open Catalog

def test (v : Person) (halt walk need : Nat) := 0<need ∧ (v=«rav-chisda» ∧ need≤halt ∨ v=«rav-sheshet» ∧ (need≤halt ∨ need≤walk))

theorem criterion (h w n : Nat) :
    test «rav-sheshet» h w n ∧ ¬test «rav-chisda» h w n ↔ h<n ∧ n≤w := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

theorem boundary (h w : Nat) :
    test «rav-sheshet» h w (h+1) ∧ ¬test «rav-chisda» h w (h+1) ↔ h<w := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

end Talmud.JourneyPrayerPause
