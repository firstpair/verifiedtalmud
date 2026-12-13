import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:1:5. Rav Hisda recognizes heave after renunciation and reacquisition of standing grain, while the discussion contrasts earlier separation from standing grain and ears.
MODEL: Include exactly the three stated cases. The flags e and r mean separated ears and completed reacquisition, with p marking effectiveness. Exclude the unspecified joint case.
-/
namespace Talmud.StandingGrainTiming
open Catalog

def test (v : Person) (e r p : Prop) := v=«rav-chisda» ∧ (¬(e ∧ r) ∧ (p ↔ e ∨ r))

theorem criterion (e r : Prop) :
    test «rav-chisda» e r True ↔ ¬(e ↔ r) := by
  simp [test] at * <;> grind

theorem boundary (e r p : Prop) (q : test «rav-chisda» e r p) :
    test «rav-chisda» (¬e) r (¬p) ↔ ¬r := by
  simp [test] at * <;> grind

end Talmud.StandingGrainTiming
