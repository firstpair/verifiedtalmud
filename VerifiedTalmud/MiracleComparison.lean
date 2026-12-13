import VerifiedTalmud.Catalog

namespace Talmud.MiracleComparison
open Catalog

/- SOURCE: Taanit 18b:8–9.
MODELING: Formalize the brothers’ objection to inferring rescue from national affiliation. Treat both qualifications as tests of the precedent, not as sufficient causes of miracles. -/

def parallel (p : Person) (sameNation : Prop) (worthy : Prop) (fitRuler : Prop) := p=«luleyanus-and-pappas» ∧ sameNation ∧ worthy ∧ fitRuler

theorem blockedTransfer (sameNation : Prop) (worthy : Prop) (fitRuler : Prop) : sameNation → (¬parallel «luleyanus-and-pappas» sameNation worthy fitRuler ↔ ¬worthy ∨ ¬fitRuler) := by
  unfold parallel at *
  grind

theorem independentObjection (sameNation : Prop) (worthy : Prop) : sameNation → (parallel «luleyanus-and-pappas» sameNation worthy True ↔ worthy) := by
  unfold parallel at *
  grind

end Talmud.MiracleComparison
