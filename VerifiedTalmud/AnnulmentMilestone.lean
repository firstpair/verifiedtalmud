import VerifiedTalmud.Catalog

namespace Talmud.AnnulmentMilestone
open Catalog
set_option autoImplicit false

def closed (p : Person) (pure : Prop) (step : Nat) :=
  pure ∧ (p = «rabbi-akiva» ∧ 1 ≤ step ∨ p ≠ «rabi» ∧ 2 ≤ step)

theorem early (p : Prop) (n : Nat) (q : Person) (h : q ≠ «rabbi-akiva») (j : q ≠ «rabi») :
    closed «rabbi-akiva» p n ∧ ¬closed q p n ↔ p ∧ n = 1 := by
  unfold closed at *
  grind

theorem totalGap (p : Prop) (n : Nat) :
    closed «rabbi-akiva» p n ∧ ¬closed «rabi» p n ↔ p ∧ 1 ≤ n := by
  have h : «rabbi-akiva» ≠ «rabi» := by decide
  unfold closed
  grind

end Talmud.AnnulmentMilestone
