import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 86b:2-5. Rav Ḥisda and Rami bar Ḥama exchange the meadow and public-domain analogies in the alternate report.
MODEL: Fix the thirty-day roadside case. True represents the second version, and the result encodes the speaker’s proposed answer.
-/
namespace Talmud.RoadsideVersions
open Catalog

def test (v : Person) (second : Prop) := if v=«rav-chisda» then second else ¬second

theorem opposition (s : Prop) :
    ¬(test «rav-chisda» s ↔ test «rami-b-hama» s) := by
  simp [test,«rav-chisda»,«rami-b-hama»] at * <;> grind

theorem recover (s t : Prop) :
    (test «rav-chisda» s ↔ test «rami-b-hama» t) ↔ ¬(s ↔ t) := by
  simp [test,«rav-chisda»,«rami-b-hama»] at * <;> grind

end Talmud.RoadsideVersions
