import VerifiedTalmud.Catalog

namespace Talmud.VinegarInference
open Catalog

/- SOURCE: Pesachim 41a:4–5.
MODELING: Read Ashi's proposed inference from Shmuel as a dichotomy. The response allows the two proposed effects to be absent together. No empirical assertion is implied. -/

def premise (p : Person) (shrinks : Prop) := p=«shmuel-(amora)» ∧ ¬shrinks

def exhaustive (shrinks : Prop) (leavens : Prop) := shrinks ∨ leavens

def candidate (p : Person) (shrinks : Prop) (leavens : Prop) := p=«rav-ashi» ∧ (¬shrinks → leavens)

theorem missingPremise (shrinks : Prop) (leavens : Prop) : premise «shmuel-(amora)» shrinks → (candidate «rav-ashi» shrinks leavens ↔ exhaustive shrinks leavens) := by
  unfold premise exhaustive candidate at *
  grind

theorem counterexampleClass (shrinks : Prop) (leavens : Prop) : ¬candidate «rav-ashi» shrinks leavens ∧ ¬exhaustive shrinks leavens ↔ ¬shrinks ∧ ¬leavens := by
  unfold exhaustive candidate at *
  grind

end Talmud.VinegarInference
