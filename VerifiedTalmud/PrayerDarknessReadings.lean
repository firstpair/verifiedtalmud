import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:2:2. Rabbi Hiyya’s darkness wording is compared to the afternoon wording assigned to Rabbi Yehuda by the Caesareans.
MODEL: Consider a literal split versus reading both as the afternoon limit. Let a≤d be the two thresholds, s select the split and t the observation time. The predicate marks that the start restriction is active. This does not resolve the alternative audience interpretation.
-/
namespace Talmud.PrayerDarknessReadings
open Catalog

def test (v : Person) (s : Prop) (a d t : Nat) := a≤d ∧ ((v=«rabbi-chiyya» ∧ (s → d≤t) ∧ (¬s → a≤t)) ∨ (v=«rabbi-yehudah-b-ilai» ∧ a≤t))

theorem criterion (a d t : Nat) :
    test «rabbi-yehudah-b-ilai» True a d t ∧ ¬test «rabbi-chiyya» True a d t ↔ a≤t ∧ t<d := by
  simp [test,«rabbi-chiyya»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (a d t : Nat) (q : test «rabbi-chiyya» False a d t) :
    test «rabbi-chiyya» True a d t ↔ d-a≤t-a := by
  simp [test,«rabbi-chiyya»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.PrayerDarknessReadings
