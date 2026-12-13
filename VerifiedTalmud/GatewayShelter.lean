import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:12:3. Samuel bar Isaac explains the unsanctified gateway by shelter from sun or rain.
MODEL: For persons excluded from sanctified space, test the weather-related use of the gateway, without extending the exemption elsewhere.
-/
namespace Talmud.GatewayShelter
open Catalog

def test (v : Person) (sanctified sun rain : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ ¬sanctified ∧ (sun ∨ rain)

theorem criterion (s r : Prop) :
    test «rabbi-shmuel-b-yitzhak» False s r ∧ ¬test «rabbi-shmuel-b-yitzhak» True s r ↔ s ∨ r := by
  simp [test] at * <;> grind

theorem boundary (g s r : Prop) :
    test «rabbi-shmuel-b-yitzhak» g s r ∧ ¬test «rabbi-shmuel-b-yitzhak» g False r ↔ ¬g ∧ s ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.GatewayShelter
