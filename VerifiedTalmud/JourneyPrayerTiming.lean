import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29b:16. Elijah counsels consultation before going, identified in Rav Hisda’s report as the traveler’s prayer.
MODEL: Formalize only the sequence in this counsel, not the final deadline for the prayer. Require a decision to travel before the prayer and departure afterwards.
-/
namespace Talmud.JourneyPrayerTiming
open Catalog

def test (v w : Person) (d p j : Nat) := v=«elijah» ∧ w=«rav-chisda» ∧ (d≤p ∧ p<j)

theorem criterion (d p j : Nat) (h : test «elijah» «rav-chisda» d p j) :
    j-d=(p-d)+(j-p) ∧ d<j := by
  simp [test,«elijah»,«rav-chisda»] at * <;> grind

theorem boundary (d p j k : Nat) (q : test «elijah» «rav-chisda» d p j) :
    test «elijah» «rav-chisda» d (p+k) j ↔ k<j-p := by
  simp [test,«elijah»,«rav-chisda»] at * <;> grind

end Talmud.JourneyPrayerTiming
