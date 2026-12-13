import VerifiedTalmud.Catalog

namespace Talmud.AddedFitness
open Catalog

/- SOURCE: Yevamot 57a:11–12.
MODELING: Two alternatives in the dilemma, without choosing a generation of Eliezer ben Jacob. Fitness means added eligibility alone. -/

def first (fitness : Prop) (eats : Prop) := fitness → eats

def second (sanctity : Prop) (eats : Prop) := sanctity → ¬eats

theorem cannotCollapse (fitness : Prop) (sanctity : Prop) (eats : Prop) : first fitness eats → second sanctity eats → ¬(fitness ∧ sanctity) := by
  unfold first second at *
  grind

theorem diagnosticConsequence (fitness : Prop) (sanctity : Prop) (eats : Prop) : first fitness eats → second sanctity eats → fitness ∨ sanctity → (eats ↔ fitness) := by
  unfold first second at *
  grind

end Talmud.AddedFitness
