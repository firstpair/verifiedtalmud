import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 2:5:3. Rabbi Hiyya bar Abba sits rather than pass before the person who is still praying behind him.
MODEL: Track completion times and permissible departure along the obstructed route. The second worshipper’s identity beyond the text’s Kahana is left open.
-/
namespace Talmud.PrayerPassageDelay
open Catalog

def test (v : Person) (h k d : Nat) := v=«rabbi-chiyya-b-abba» ∧ (h≤d ∧ k≤d)

theorem criterion (h k x : Nat) :
    test «rabbi-chiyya-b-abba» h k (h+x) ↔ k-h≤x := by
  simp [test] at * <;> grind

theorem boundary (h k d : Nat) (q : test «rabbi-chiyya-b-abba» h k d) (r : h<k) :
    d-h=(k-h)+(d-k) ∧ ¬test «rabbi-chiyya-b-abba» h k h := by
  simp [test] at * <;> grind

end Talmud.PrayerPassageDelay
