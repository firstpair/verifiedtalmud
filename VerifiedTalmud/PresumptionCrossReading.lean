import VerifiedTalmud.Catalog

namespace Talmud.PresumptionCrossReading
open Catalog
set_option autoImplicit false

def candidate (p : Person) (c s : Prop) := (p=«rabi» ∧ c ∧ ¬s) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ c ∧ s)

theorem first_clause (c : Prop) (x : c) : candidate «rabi» c False ∧ candidate «rabbi-eliezer-b-hyrcanus» c True := by
  have distinct : «rabi» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold candidate at *
  grind

theorem joint (c s : Prop) (x : candidate «rabi» c s ∨ candidate «rabbi-eliezer-b-hyrcanus» c s) (h : s) : candidate «rabbi-eliezer-b-hyrcanus» c s ∧ ¬candidate «rabi» c s ∧ c := by
  have distinct : «rabi» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold candidate at *
  grind

end Talmud.PresumptionCrossReading
