import VerifiedTalmud.Catalog

namespace Talmud.CombinedFoodMeasures
open Catalog

/- SOURCE: Shabbat 91a:7.
MODELING: Restrict Rava's question to an olive amount below the fig measure which brings existing food to the egg threshold. Do not settle the legal issue. -/

def puzzle (p : Person) (stock : Nat) (olive : Nat) (egg : Nat) (fig : Nat) := p=rava ∧ stock<egg ∧ egg≤stock+olive ∧ olive<fig

theorem competingThresholds (stock : Nat) (olive : Nat) (egg : Nat) (fig : Nat) : puzzle rava stock olive egg fig → 0<egg-stock ∧ egg-stock<fig := by
  unfold puzzle at *
  grind

theorem exactWitnessInterval (stock : Nat) (olive : Nat) (egg : Nat) (fig : Nat) : olive<fig → (puzzle rava stock olive egg fig ↔ egg-olive≤stock ∧ stock<egg) := by
  unfold puzzle at *
  grind

end Talmud.CombinedFoodMeasures
