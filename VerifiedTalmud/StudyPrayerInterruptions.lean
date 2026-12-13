import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 5a:14-16. Rabbi Hiyya bar Abba reports Rabbi Yohanan’s inclusive answer to separate study and prayer tests.
MODEL: Toggle the inclusive rejoinder with h, and select study rather than prayer with r. In the class at issue an interruption does not itself exclude. Neither initial view is assigned to a particular speaker.
-/
namespace Talmud.StudyPrayerInterruptions
open Catalog

def test (v w : Person) (h r s p : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (h ∨ (r → ¬s) ∧ (¬r → ¬p))

theorem criterion (r s p : Prop) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True r s p ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False r s p ↔ (r ∧ s ∨ ¬r ∧ p) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s p : Prop) :
    (∀ r : Prop, test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True r s p ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False r s p) ↔ s ∧ p := by
  constructor
  · intro h
    have h₁ := h True
    have h₂ := h False
    simp [test] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · intro h r
    simp [test,h.1,h.2]

end Talmud.StudyPrayerInterruptions
