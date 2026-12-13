import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 10:1:4. Natan distinguishes the school of Shammai from the Sages after the father has acted and the husband dies.
MODEL: Model the Sages’ reading of the husband’s prior confirmation. Compare with the need for a second act only where there was no confirmation.
-/
namespace Talmud.ResidualVowPower
open Catalog

def dissolved (reporter : Person) (sages confirmed repeated : Prop) :=
  reporter=«rabbi-natan-habavli» ∧ ¬confirmed ∧ (sages ∨ repeated)

theorem difference (c r : Prop) :
    dissolved «rabbi-natan-habavli» True c r ∧ ¬dissolved «rabbi-natan-habavli» False c r ↔ ¬c ∧ ¬r := by
  simp [dissolved] <;> grind

theorem futile (c : Prop) :
    (∀ r, ¬dissolved «rabbi-natan-habavli» True c r) ↔ c := by
  simp [dissolved]

end Talmud.ResidualVowPower
