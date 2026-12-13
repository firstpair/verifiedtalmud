import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:4-6. Abaye adduces study and kindness. Rabba fears a possible intervening sin, as in the interpretation of Jacob’s fear.
MODEL: Follow the bracketed reading Rabbah. Compare prima facie grounds with assurance after excluding a possible defeater. Fear does not establish actual sin.
-/
namespace Talmud.ProtectionDefeater
open Catalog

def test (v : Person) (torah kindness risk : Prop) := v=«abaye» ∧ torah ∧ kindness ∨ v=«rabbah-b-nachmani» ∧ torah ∧ kindness ∧ ¬risk

theorem criterion (t k r : Prop) :
    test «abaye» t k r ∧ ¬test «rabbah-b-nachmani» t k r ↔ t ∧ k ∧ r := by
  simp [test,«abaye»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (t k r : Prop) :
    ¬test «abaye» t k r → (¬test «rabbah-b-nachmani» t k r ∧ ¬test «rabbah-b-nachmani» t k False) := by
  simp [test,«abaye»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.ProtectionDefeater
