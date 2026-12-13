import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 51b:18-20. Two transmissions differ on whether Abaye’s priestly-benefit restriction extends to shared ownership.
MODEL: Represent the latter-clause version by a true flag. Compare only benefit to priests.
-/
namespace Talmud.SharedGarden
open Catalog

def test (v : Person) (strict shared priests : Prop) := v=«abaye» ∧ (¬priests ∨ shared ∧ ¬strict)

theorem gap (s p : Prop) :
    (test «abaye» False s p ∧ ¬test «abaye» True s p) ↔ s ∧ p := by
  simp [test] at * <;> grind

theorem diagnosis (s p : Prop) (h : test «abaye» False s p) (k : p) :
    s ∧ ¬test «abaye» True s p := by
  simp [test] at * <;> grind

end Talmud.SharedGarden
