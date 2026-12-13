import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63a:23-25. Hanina’s visitors invoke his public recognition of their standing against his subsequent dismissal.
MODEL: For Rabbi Yose and his companion model the challenge to retracting an endorsement on the strength of the purity and permission disagreements alone. Other grounds are outside the test.
-/
namespace Talmud.DiasporaEndorsement
open Catalog

def test (v w : Person) (e a b r : Prop) := v=«rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» ∧ w=«rabbi-yose-b-kippar» ∧ ((e ∧ (a ∨ b) → ¬r))

theorem criterion (e a b : Prop) :
    test «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» «rabbi-yose-b-kippar» e a b False ∧ ¬test «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» «rabbi-yose-b-kippar» e a b True ↔ e ∧ (a ∨ b) := by
  simp [test,«rabbi-hanina-the-son-of-rabbi-yehoshuas-brother»,«rabbi-yose-b-kippar»] at * <;> grind

theorem boundary (e a b r : Prop) :
    test «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» «rabbi-yose-b-kippar» e a False r ∧ test «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» «rabbi-yose-b-kippar» e False b r ↔ test «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» «rabbi-yose-b-kippar» e a b r := by
  simp [test,«rabbi-hanina-the-son-of-rabbi-yehoshuas-brother»,«rabbi-yose-b-kippar»] at * <;> grind

end Talmud.DiasporaEndorsement
