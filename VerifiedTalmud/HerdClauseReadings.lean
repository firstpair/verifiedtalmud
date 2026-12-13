import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 70b:6-8. Rav reconstructs the festival companion reading for Ben Dortai while Rav Ashi redirects the verse to surplus.
MODEL: Hold the ordinary Paschal offering restricted to flock. Track a viable explanation of the herd phrase by a companion or by surplus assigned to peace offerings. Neither reading licenses cattle for the ordinary offering.
-/
namespace Talmud.HerdClauseReadings
open Catalog

def test (v : Person) (h c s : Prop) := ¬h ∧ (v=«rav» ∧ c ∨ v=«rav-ashi» ∧ s)

theorem criterion (h c s : Prop) :
    test «rav» h c s ∧ test «rav-ashi» h c s ↔ ¬h ∧ c ∧ s := by
  simp [test,«rav»,«rav-ashi»] at * <;> grind

theorem boundary (h c s : Prop) (q : test «rav» h c s ∨ test «rav-ashi» h c s) :
    ¬test «rav» h c s ↔ ¬c ∧ s := by
  simp [test,«rav»,«rav-ashi»] at * <;> grind

end Talmud.HerdClauseReadings
