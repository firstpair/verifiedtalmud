import VerifiedTalmud.Catalog

namespace Talmud.VigilanceDistinction
open Catalog

/- SOURCE: Pesachim 36a:13.
MODELING: Compare unrestricted transfer of the meal-offering practice with the objection requiring vigilance. Guarded represents actual prevention of leavening. -/

def transfer (guarded : Prop) (warm : Prop) := warm ∧ guarded

def limited (vigilant : Prop) (guarded : Prop) (warm : Prop) := warm ∧ guarded ∧ vigilant

theorem groundOfObjection (vigilant : Prop) (guarded : Prop) (warm : Prop) : transfer guarded warm ∧ ¬limited vigilant guarded warm ↔ warm ∧ guarded ∧ ¬vigilant := by
  unfold transfer limited at *
  grind

theorem noDisputeOnVigilantCases (vigilant : Prop) (guarded : Prop) (warm : Prop) : vigilant → (transfer guarded warm ↔ limited vigilant guarded warm) := by
  unfold transfer limited at *
  grind

end Talmud.VigilanceDistinction
