import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 26a:2. Rabbi Yehuda relocates Akavya’s reported leniency from plucked wool followed by death to shed wool followed by slaughter.
MODEL: Restrict comparison to the two expressly described histories of a blemished firstborn.
-/
namespace Talmud.WoolHistories
open Catalog

def test (v : Person) (shed slaughter : Prop) := v=«rabbi-yehudah-b-ilai» ∧ shed ∧ slaughter

theorem omission (s t : Prop) :
    ((s ∨ t) ∧ ¬test «rabbi-yehudah-b-ilai» s t) ↔ ¬(s ↔ t) := by
  simp [test] at * <;> grind

theorem inference (s t : Prop) (h : s ↔ t) :
    (test «rabbi-yehudah-b-ilai» s t ↔ s) ∧ (test «rabbi-yehudah-b-ilai» s t ↔ t) := by
  simp [test] at * <;> grind

end Talmud.WoolHistories
